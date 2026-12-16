import AO.Orientation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# Rooted acyclic orientations

We use a direct proof of the cone and bipartition identities, avoiding an
appeal to the chromatic polynomial. A rooted orientation is acyclic and
every vertex in the given set can be reached from the distinguished root.
Unused edge signs are set to false to avoid artificial multiplicities.
-/

noncomputable section
open Classical Relation
namespace AO.Orientation

variable {V E : Type*} (G : Graph V E)

def Inside (S : Set V) (e : E) : Prop := G.tail e ∈ S ∧ G.head e ∈ S
def Step (S : Set V) (s : E → Bool) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ Arc G s x y

structure Rooted (S : Set V) (u : V) (s : E → Bool) : Prop where
  mem : u ∈ S
  norm : ∀ e, ¬Inside G S e → s e = false
  inc : ∃ f : V → ℤ, ∀ x y, Step G S s x y → f x < f y
  reach : ∀ x ∈ S, ReflTransGen (Step G S s) u x

abbrev Obj (S : Set V) (u : V) := {s : E → Bool // Rooted G S u s}

def Z [Fintype E] (S : Set V) (u : V) : ℕ := Fintype.card (Obj G S u)

variable {S W : Set V} {s t : E → Bool} {x y u v : V}

theorem le_reach {f : V → ℤ} (hf : ∀ a b, Step G S s a b → f a < f b)
    (h : ReflTransGen (Step G S s) x y) : f x ≤ f y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hl ih => exact le_trans ih (hf _ _ hl).le

theorem no_return (hs : Rooted G S u s) (hx : x ∈ S) :
    ¬ Step G S s x u := by
  obtain ⟨f,hf⟩ := hs.inc
  exact fun h => not_lt_of_ge (le_reach G hf (hs.reach x hx)) (hf _ _ h)

theorem abs_bound [Fintype V] (f : V → ℤ) (x : V) :
    |f x| ≤ ∑ v, |f v| :=
  Finset.single_le_sum (f := fun v => |f v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

section Cone

def cone : Graph (Option V) (E ⊕ V) :=
  ⟨Sum.elim (some ∘ G.tail) (fun _ => none), Sum.elim (some ∘ G.head) some⟩

def liftSign (s : E → Bool) : E ⊕ V → Bool := Sum.elim s (fun _ => true)

theorem cone_src (a : E ⊕ V → Bool) (e : E) :
    src (cone G) a (.inl e) = some (src G (fun i => a (.inl i)) e) := by
  simp only [src,cone,Sum.elim_inl,Function.comp_apply]
  split_ifs <;> rfl

theorem cone_dst (a : E ⊕ V → Bool) (e : E) :
    dst (cone G) a (.inl e) = some (dst G (fun i => a (.inl i)) e) := by
  simp only [dst,cone,Sum.elim_inl,Function.comp_apply]
  split_ifs <;> rfl

theorem cone_lift [Fintype V] (hs : Ranked G s) :
    Rooted (cone G) Set.univ none (liftSign s) := by
  refine ⟨Set.mem_univ _, fun e he => (he ⟨Set.mem_univ _,Set.mem_univ _⟩).elim, ?_, ?_⟩
  · obtain ⟨f,hf⟩ := hs
    let g : Option V → ℤ := fun x => x.elim (-(∑ v, |f v|) - 1) f
    refine ⟨g, ?_⟩
    rintro _ _ ⟨_,_,e,rfl,rfl⟩
    cases e with
    | inl e =>
      rw [cone_src,cone_dst]
      exact hf e
    | inr x =>
      change -(∑ v, |f v|) - 1 < f x
      have hx := abs_bound f x
      linarith [neg_le_abs (f x)]
  · rintro (_|x) _
    · exact .refl
    · exact .single ⟨Set.mem_univ _,Set.mem_univ _,.inr x,rfl,rfl⟩

theorem cone_restrict {a : E ⊕ V → Bool} (ha : Rooted (cone G) Set.univ none a) :
    Ranked G (fun e => a (.inl e)) := by
  obtain ⟨g,hg⟩ := ha.inc
  refine ⟨g ∘ some,fun e => ?_⟩
  apply hg
  exact ⟨Set.mem_univ _,Set.mem_univ _,.inl e,cone_src G a e,cone_dst G a e⟩

theorem cone_outgoing {a : E ⊕ V → Bool} (ha : Rooted (cone G) Set.univ none a) (z : V) :
    a (.inr z) = true := by
  cases hz : a (.inr z) with
  | true => rfl
  | false =>
    exfalso
    apply no_return (cone G) ha (Set.mem_univ (some z))
    exact ⟨Set.mem_univ _,Set.mem_univ _,.inr z,by simp [src,hz,cone],by simp [dst,hz,cone]⟩

def coneEquiv [Fintype V] : {s // Ranked G s} ≃ Obj (cone G) Set.univ none where
  toFun s := ⟨liftSign s.val, cone_lift G s.property⟩
  invFun a := ⟨fun i => a.val (.inl i), cone_restrict G a.property⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    funext e
    cases e with
    | inl i => rfl
    | inr z => exact (cone_outgoing G a.property z).symm

theorem cone_identity [Fintype V] [Fintype E] :
    Z (cone G) Set.univ none = count G := by
  letI : DecidableEq (E ⊕ V) := Classical.typeDecidableEq _
  unfold Z
  rw [← Fintype.card_congr (coneEquiv G), Fintype.card_subtype, Finset.card_filter]
  rfl

end Cone

section Cut

/-- Two endpoints of a specified edge, in either order. -/
def Adj (a b : V) : Prop :=
  ∃ e, (G.tail e = a ∧ G.head e = b) ∨ (G.tail e = b ∧ G.head e = a)

theorem adj_symm (h : Adj G u v) : Adj G v u := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

theorem step_adj (h : Step G S s x y) : Adj G x y := by
  obtain ⟨_,_,e,rfl,rfl⟩ := h
  refine ⟨e,?_⟩
  by_cases he : s e = true <;> simp [src,dst,he]

theorem step_either (hx : x ∈ S) (hy : y ∈ S) (h : Adj G x y) (s : E → Bool) :
    Step G S s x y ∨ Step G S s y x := by
  suffices aux : ∀ a b, a ∈ S → b ∈ S → ∀ e, G.tail e = a → G.head e = b →
      Step G S s a b ∨ Step G S s b a by
    obtain ⟨e,⟨h1,h2⟩|⟨h1,h2⟩⟩ := h
    · exact aux _ _ hx hy e h1 h2
    · exact (aux _ _ hy hx e h1 h2).symm
  rintro _ _ ha hb e rfl rfl
  cases h : s e with
  | true => exact Or.inl ⟨ha,hb,e,by simp [src,h],by simp [dst,h]⟩
  | false => exact Or.inr ⟨hb,ha,e,by simp [src,h],by simp [dst,h]⟩

theorem inside_iff (S : Set V) (s : E → Bool) (e : E) :
    Inside G S e ↔ src G s e ∈ S ∧ dst G s e ∈ S := by
  by_cases h : s e = true <;> simp [Inside,src,dst,h,and_comm]

theorem step_of_eq (h : ∀ e, Inside G S e → s e = t e)
    (ha : Step G S s x y) : Step G S t x y := by
  obtain ⟨hx,hy,e,rfl,rfl⟩ := ha
  have he := h e ((inside_iff G S s e).mpr ⟨hx,hy⟩)
  exact ⟨hx,hy,e,by simp only [src,he],by simp only [dst,he]⟩

theorem step_congr (h : ∀ e, Inside G S e → s e = t e) :
    Step G S s x y ↔ Step G S t x y :=
  ⟨step_of_eq G h, step_of_eq G (fun e he => (h e he).symm)⟩

theorem step_mono (h : W ⊆ S) (ha : Step G W s x y) : Step G S s x y :=
  ⟨h ha.1,h ha.2.1,ha.2.2⟩

def zone (S : Set V) (s : E → Bool) (r : V) :=
  {z | ReflTransGen (Step G S s) r z}

theorem zone_sub (hr : v ∈ S) : zone G S s v ⊆ S := by
  intro z h
  change ReflTransGen _ v z at h
  cases h with
  | refl => exact hr
  | tail _ h => exact h.2.1

def ClosedIn (S W : Set V) (s : E → Bool) : Prop :=
  ∀ ⦃x y⦄, Step G S s x y → x ∈ W → y ∈ W

theorem zone_closed : ClosedIn G S (zone G S s v) s := by
  intro a b hab ha
  exact ReflTransGen.tail ha hab

theorem closed_reach (h : ClosedIn G S W s) (hx : x ∈ W)
    (p : ReflTransGen (Step G S s) x y) : y ∈ W := by
  induction p with
  | refl => exact hx
  | tail _ hxy ih => exact h hxy ih

theorem zone_excludes (hs : Rooted G S u s) (hv : v ∈ S) (huv : Adj G u v) :
    u ∉ zone G S s v := by
  have huv' := (step_either G hs.mem hv huv s).resolve_right (no_return G hs hv)
  obtain ⟨f,hf⟩ := hs.inc
  exact fun h => not_lt_of_ge (le_reach G hf h) (hf _ _ huv')

def mask (S : Set V) (s : E → Bool) (e : E) :=
  if Inside G S e then s e else false

theorem mask_step : Step G S (mask G S s) x y ↔ Step G S s x y :=
  step_congr G fun _ h => if_pos h

theorem mask_rooted_aux {B : Set V} (hs : Rooted G S u s)
    (hb : v ∈ B) (hBS : B ⊆ S)
    (h : ∀ x ∈ B, ReflTransGen (Step G B s) v x) :
    Rooted G B v (mask G B s) := by
  refine ⟨hb,fun e he => if_neg he,?_,?_⟩
  · obtain ⟨f,hf⟩ := hs.inc
    exact ⟨f,fun _ _ hxy => hf _ _ (step_mono G hBS ((mask_step G).mp hxy))⟩
  · exact fun x hx => ReflTransGen.mono (fun _ _ hxy => (mask_step G).mpr hxy) (h x hx)

theorem mask_zone (hs : Rooted G S u s) (hv : v ∈ S) (hw : zone G S s v = W) :
    Rooted G W v (mask G W s) := by
  subst W
  refine mask_rooted_aux G hs .refl (zone_sub G hv) ?_
  intro z hz
  change ReflTransGen _ v z at hz
  induction hz with
  | refl => exact .refl
  | tail p h ih => exact .tail ih ⟨p,.tail p h,h.2.2⟩

theorem mask_outside (hs : Rooted G S u s) (hu : u ∉ W)
    (hc : ClosedIn G S W s) :
    Rooted G (S \ W) u (mask G (S \ W) s) := by
  refine mask_rooted_aux G hs ⟨hs.mem,hu⟩ Set.diff_subset ?_
  intro z hz
  have aux : ∀ {x}, ReflTransGen (Step G S s) u x → x ∉ W →
      ReflTransGen (Step G (S \ W) s) u x := by
    intro x p
    induction p with
    | refl => exact fun _ => .refl
    | tail _ h ih =>
      intro hx
      have hn := mt (hc h) hx
      exact .tail (ih hn) ⟨⟨h.1,hn⟩,⟨h.2.1,hx⟩,h.2.2⟩
  exact aux (hs.reach _ hz.1) hz.2

end Cut

abbrev Piece (S : Set V) (u : V) := {W : Set V // W ⊆ S ∧ W.Nonempty ∧ u ∉ W}

def edgeCount [Fintype E] (S : Set V) : ℕ := Fintype.card {e // Inside G S e}

def crossCount [Fintype E] (S W : Set V) : ℕ :=
  Fintype.card {e // Inside G S e ∧ ¬ Inside G W e ∧ ¬ Inside G (S \ W) e}

section Glue

/-- Combine signs on U=S\W and W by orienting every crossing edge from U to W. -/
def combine (S W : Set V) (s t : E → Bool) (e : E) : Bool :=
  if Inside G S e then
    if G.tail e ∈ W then (if G.head e ∈ W then t e else false)
    else (if G.head e ∈ W then true else s e)
  else false

theorem combine_left (S W : Set V) (s t : E → Bool) {e : E}
    (h : Inside G (S \ W) e) : combine G S W s t e = s e := by
  have hS : Inside G S e := ⟨h.1.1,h.2.1⟩
  simp [combine,hS,h.1.2,h.2.2]

theorem combine_right (hWS : W ⊆ S) (s t : E → Bool) {e : E}
    (h : Inside G W e) : combine G S W s t e = t e := by
  have hS : Inside G S e := ⟨hWS h.1,hWS h.2⟩
  simp [combine,hS,h.1,h.2]

theorem combine_closed (S W : Set V) (s t : E → Bool) :
    ClosedIn G S W (combine G S W s t) := by
  rintro x y ⟨hx,hy,e,rfl,rfl⟩ hsrc
  have hS := (inside_iff G S (combine G S W s t) e).mpr ⟨hx,hy⟩
  by_cases ha : G.tail e ∈ W <;> by_cases hb : G.head e ∈ W <;>
    simp [src,dst,combine,hS,ha,hb] at hsrc ⊢
  · split_ifs <;> assumption
  · split_ifs at hsrc <;> contradiction

theorem combine_mask (hS : Rooted G S u s) (hc : ClosedIn G S W s) :
    combine G S W (mask G (S \ W) s) (mask G W s) = s := by
  funext e
  by_cases he : Inside G S e
  · by_cases ha : G.tail e ∈ W
    · by_cases hb : G.head e ∈ W
      · simp [combine,he,ha,hb,mask,show Inside G W e from ⟨ha,hb⟩]
      · have hfalse : s e = false := by
          cases hs : s e with
          | false => rfl
          | true =>
            have hstep : Step G S s (G.tail e) (G.head e) :=
              ⟨he.1,he.2,e,by simp [src,hs],by simp [dst,hs]⟩
            exact (hb (hc hstep ha)).elim
        simp [combine,he,ha,hb,hfalse]
    · by_cases hb : G.head e ∈ W
      · have htrue : s e = true := by
          cases hs : s e with
          | true => rfl
          | false =>
            have hstep : Step G S s (G.head e) (G.tail e) :=
              ⟨he.2,he.1,e,by simp [src,hs],by simp [dst,hs]⟩
            exact (ha (hc hstep hb)).elim
        simp [combine,he,ha,hb,htrue]
      · have h : Inside G (S \ W) e := ⟨⟨he.1,ha⟩,⟨he.2,hb⟩⟩
        rw [combine_left G S W _ _ h]
        exact if_pos h
  · simp [combine,he,hS.norm e he]

theorem mask_combine_left (hs : Rooted G (S \ W) u s) :
    mask G (S \ W) (combine G S W s t) = s := by
  funext e
  by_cases h : Inside G (S \ W) e
  · exact (if_pos h).trans (combine_left G S W s t h)
  · exact (if_neg h).trans (hs.norm e h).symm

theorem mask_combine_right (hWS : W ⊆ S) (ht : Rooted G W v t) :
    mask G W (combine G S W s t) = t := by
  funext e
  by_cases h : Inside G W e
  · exact (if_pos h).trans (combine_right G hWS s t h)
  · exact (if_neg h).trans (ht.norm e h).symm

theorem combine_inc [Fintype V] (hWS : W ⊆ S) (hs : Rooted G (S \ W) u s)
    (ht : Rooted G W v t) :
    ∃ f : V → ℤ, ∀ x y, Step G S (combine G S W s t) x y → f x < f y := by
  obtain ⟨f,hf⟩ := hs.inc
  obtain ⟨g,hg⟩ := ht.inc
  let A := ∑ z, |f z|
  let B := ∑ z, |g z|
  refine ⟨fun z => if z ∈ W then 1+B+g z else f z-A,?_⟩
  intro a b h
  by_cases ha : a ∈ W
  · have hb := combine_closed G S W s t h ha
    simp only [if_pos ha,if_pos hb]
    apply add_lt_add_left
    apply hg
    exact step_of_eq G (fun e he => combine_right G hWS s t he) ⟨ha,hb,h.2.2⟩
  · by_cases hb : b ∈ W
    · simp only [if_neg ha,if_pos hb]
      have hA : f a ≤ A := le_trans (le_abs_self _) (abs_bound f a)
      have hB : -g b ≤ B := le_trans (neg_le_abs _) (abs_bound g b)
      linarith
    · simp only [if_neg ha,if_neg hb]
      apply sub_lt_sub_right
      apply hf
      exact step_of_eq G (fun e he => combine_left G S W s t he)
        ⟨⟨h.1,ha⟩,⟨h.2.1,hb⟩,h.2.2⟩

theorem combine_reach_right (hWS : W ⊆ S) (ht : Rooted G W v t) (hx : x ∈ W) :
    ReflTransGen (Step G S (combine G S W s t)) v x := by
  apply ReflTransGen.mono _ (ht.reach x hx)
  exact fun _ _ h => step_mono G hWS (step_of_eq G
    (fun e he => (combine_right G hWS s t he).symm) h)

theorem combine_zone (hWS : W ⊆ S) (ht : Rooted G W v t) :
    zone G S (combine G S W s t) v = W := by
  ext z
  exact ⟨closed_reach G (combine_closed G S W s t) ht.mem,
    fun hz => combine_reach_right G hWS ht hz⟩

theorem combine_rooted [Fintype V] (hWS : W ⊆ S) (hadj : Adj G u v)
    (hs : Rooted G (S \ W) u s) (ht : Rooted G W v t) :
    Rooted G S u (combine G S W s t) := by
  refine ⟨hs.mem.1,fun e he => if_neg he,combine_inc G hWS hs ht,?_⟩
  intro z hz
  by_cases hw : z ∈ W
  · have step := (step_either G hs.mem.1 (hWS ht.mem) hadj (combine G S W s t)).resolve_right
      (fun h => hs.mem.2 (combine_closed G S W s t h ht.mem))
    exact .head step (combine_reach_right G hWS ht hw)
  · apply ReflTransGen.mono _ (hs.reach z ⟨hz,hw⟩)
    exact fun _ _ h => step_mono G Set.diff_subset (step_of_eq G
      (fun e he => (combine_left G S W s t he).symm) h)

end Glue

end AO.Orientation
