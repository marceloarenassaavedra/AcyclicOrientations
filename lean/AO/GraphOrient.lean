import AO.GraphRank

/-! Deletion and contraction for feasible orientations. A contracted edge
requires equal heights. A deleted edge has a fixed unused sign. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation
namespace AO.Cone

variable {V E : Type} (G : Graph V E) (A S : Finset E)
variable (t : E → Bool) (e : E)

def Feasible (f : V → ℤ) := Same G A f ∧ ∀ x ∈ S, f (src G t x) < f (dst G t x)
def Possible := ∃ f, Feasible G A S t f
def Normal := ∀ x ∉ S, t x = false

def term := if Normal S t ∧ Possible G A S t then (1:ℕ) else 0

def flip (t : E → Bool) (e : E) : E → Bool := fun x => if x = e then !(t x) else t x

lemma flip_flip : flip (flip t e) e = t := by
  funext x
  by_cases h : x = e <;> simp [flip,h]

variable {e S} (he : e ∉ S) (ht : t e = false)

include ht in
private lemma possible_false :
    Possible G A (insert e S) t ↔ ∃ f, Feasible G A S t f ∧ f (G.head e) < f (G.tail e) := by
  unfold Possible
  refine exists_congr fun f => ?_
  simp only [Feasible, forall_mem_insert, src, dst, ht, Bool.false_eq_true, if_false]
  tauto

include he ht in
private lemma possible_true :
    Possible G A (insert e S) (flip t e) ↔
      ∃ f, Feasible G A S t f ∧ f (G.tail e) < f (G.head e) := by
  unfold Possible
  refine exists_congr fun f => ?_
  have hsrc (x) (hx : x ∈ S) : src G (flip t e) x = src G t x := by
    have hn : x ≠ e := by rintro rfl; exact he hx
    simp [src, flip, hn]
  have hdst (x) (hx : x ∈ S) : dst G (flip t e) x = dst G t x := by
    have hn : x ≠ e := by rintro rfl; exact he hx
    simp [dst, flip, hn]
  have hs : src G (flip t e) e = G.tail e := by simp [src,flip,ht]
  have hd : dst G (flip t e) e = G.head e := by simp [dst,flip,ht]
  simp only [Feasible, forall_mem_insert, hs, hd]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨h1,fun x hx => by rw [← hsrc x hx,← hdst x hx]; exact h3 x hx⟩,h2⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h1,h3,fun x hx => by rw [hsrc x hx,hdst x hx]; exact h2 x hx⟩

lemma possible_eq :
    Possible G (insert e A) S t ↔ ∃ f, Feasible G A S t f ∧ f (G.tail e) = f (G.head e) := by
  unfold Possible
  refine exists_congr fun f => ?_
  simp only [Feasible,Same,forall_mem_insert]
  tauto

variable {g : V → Bool} (hg : Same G A g) (hne : g (G.tail e) ≠ g (G.head e))

include he ht hg hne in
lemma both_iff :
    Possible G A (insert e S) t ∧ Possible G A (insert e S) (flip t e) ↔
    Possible G (insert e A) S t := by
  rw [possible_false G A t ht, possible_true G A t he ht, possible_eq]
  let x := G.tail e
  let y := G.head e
  constructor
  · rintro ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩
    refine ⟨fun z => (v y - v x) * u z + (u x - u y) * v z, ⟨?_,?_⟩,?_⟩
    · intro j hj
      simp only [hu.1 j hj,hv.1 j hj]
    · intro j hj
      exact add_lt_add (mul_lt_mul_of_pos_left (hu.2 j hj) (sub_pos.mpr hv'))
        (mul_lt_mul_of_pos_left (hv.2 j hj) (sub_pos.mpr hu'))
    · unfold x y
      ring
  · rintro ⟨f,hf,hf'⟩
    let k (a : V) (z : V) := 2 * f z + if g z = g a then 1 else 0
    have hk (a : V) : Feasible G A S t (k a) := by
      constructor
      · intro j hj
        simp only [k, hg j hj, hf.1 j hj]
      · intro j hj
        have := hf.2 j hj
        unfold k
        split_ifs <;> omega
    exact ⟨⟨k x, hk x, by simp [k,x,hne.symm,hf']⟩,
      k y, hk y, by simp [k,y,hne,hf']⟩

include he ht hg hne in
lemma either_iff :
    Possible G A (insert e S) t ∨ Possible G A (insert e S) (flip t e) ↔
    Possible G A S t := by
  constructor
  · rw [possible_false G A t ht, possible_true G A t he ht]
    rintro (⟨f,hf,_⟩ | ⟨f,hf,_⟩) <;> exact ⟨f,hf⟩
  rintro ⟨f,hf⟩
  rcases lt_trichotomy (f (G.tail e)) (f (G.head e)) with h|h|h
  · exact .inr ((possible_true G A t he ht).mpr ⟨f,hf,h⟩)
  · exact .inl (((both_iff G A t he ht hg hne).mpr ((possible_eq G A t).mpr ⟨f,hf,h⟩)).1)
  · exact .inl ((possible_false G A t ht).mpr ⟨f,hf,h⟩)

include he ht hg hne in
private lemma term_at_false :
    term G A (insert e S) t + term G A (insert e S) (flip t e) =
    term G A S t + term G (insert e A) S t + (term G A S (flip t e) + term G (insert e A) S (flip t e)) := by
  have h1 : Normal (insert e S) t ↔ Normal S t := by
    constructor
    · intro h x hx
      by_cases heq : x = e
      · exact heq.symm ▸ ht
      exact h _ (by simp [heq,hx])
    exact fun h x hx => h x (fun hu => hx (mem_insert_of_mem hu))
  have h2 : Normal (insert e S) (flip t e) ↔ Normal S t := by
    rw [← h1]
    constructor
    · intro h x hx
      have : x ≠ e := fun heq => hx (mem_insert.mpr (.inl heq))
      simpa [flip,this] using h x hx
    · intro h x hx
      have : x ≠ e := fun heq => hx (mem_insert.mpr (.inl heq))
      simp [flip,this,h x hx]
  have h3 : ¬ Normal S (flip t e) := fun h => by simpa [flip,ht] using h e he
  simp only [term,h1,h2,h3,false_and,if_false,zero_add,add_zero,
    ← either_iff G A t he ht hg hne, ← both_iff G A t he ht hg hne]
  by_cases ho : Normal S t <;> by_cases ha : Possible G A (insert e S) t <;>
    by_cases hb : Possible G A (insert e S) (flip t e) <;> simp [ho,ha,hb]

include he hg hne in
private lemma term_pair :
    term G A (insert e S) t + term G A (insert e S) (flip t e) =
    term G A S t + term G (insert e A) S t + (term G A S (flip t e) + term G (insert e A) S (flip t e)) := by
  cases h : t e with
  | false => exact term_at_false G A t he h hg hne
  | true =>
    have hf : flip t e e = false := by simp [flip,h]
    have hp := term_at_false G A (flip t e) he hf hg hne
    rw [flip_flip] at hp
    omega

variable [Fintype E]

def ways (S : Finset E) := ∑ t, term G A S t

include he hg hne in
theorem delete_contract :
    ways G A (insert e S) = ways G A S + ways G (insert e A) S := by
  have hinv : Function.Involutive (fun t : E → Bool => flip t e) := fun t => flip_flip t e
  have hs (f : (E → Bool) → ℕ) : ∑ t, f (flip t e) = ∑ t, f t :=
    Equiv.sum_comp hinv.toPerm f
  have hsum := sum_congr (s₁ := univ) rfl (fun t _ => term_pair G A t he hg hne)
  simp only [sum_add_distrib, hs] at hsum
  unfold ways
  omega

lemma ways_count : ways G ∅ univ = count G := by
  unfold ways count
  apply sum_congr rfl
  intro t _
  simp [term, Normal, Possible, Feasible, Same, Ranked, Increasing]

lemma ways_empty : ways G A ∅ = 1 := by
  unfold ways
  rw [sum_eq_single (fun _ => false)]
  · have hp : Possible G A ∅ (fun _ => false) :=
      ⟨fun _ => 0,fun _ _ => rfl,by simp⟩
    simp [term,Normal,hp]
  · intro t _ h
    exact if_neg (fun ht => h (funext (fun x => ht.1 x (not_mem_empty _))))
  · simp

end AO.Cone
