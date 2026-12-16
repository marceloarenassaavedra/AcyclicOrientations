import AO.Flats
import AO.Partition

/-! Shuffling lists of labelled edge layers. The order of the enumeration is
the same as that of Profiles.shuffle, but labels prevent any double counting. -/
namespace AO.Flats
noncomputable section
open Classical Finset AO.Orientation

variable {α β : Type}

theorem flat_nodup {l : List α} {f : α → List β} (hl : l.Nodup)
    (hn : ∀ a ∈ l, (f a).Nodup)
    (hu : ∀ a ∈ l, ∀ b ∈ l, ∀ z ∈ f a, z ∈ f b → a = b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    exact ⟨hn a (by simp),ih h.2 (fun b hb => hn b (.tail _ hb))
      (fun b hb c hc => hu b (.tail _ hb) c (.tail _ hc)),by
        intro z hz hf
        obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hf
        exact h.1 ((hu a (by simp) b (.tail _ hb) z hz hb').symm ▸ hb)⟩

def mix : List α → List α → List (List α)
  | [], ys => [ys]
  | x::xs, [] => [x::xs]
  | x::xs, y::ys => ((mix xs (y::ys)).map (x :: ·)) ++
      ((mix (x::xs) ys).map (y :: ·))
termination_by xs ys => xs.length + ys.length

theorem mix_left (a : α) {x y z : List α} (h : z ∈ mix x y) : a::z ∈ mix (a::x) y := by
  cases y with
  | nil =>
    cases x <;> simp [mix] at h <;> simp [mix,h]
  | cons => rw [mix]; exact List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem mix_right (a : α) {x y z : List α} (h : z ∈ mix x y) : a::z ∈ mix x (a::y) := by
  cases x with
  | nil => simp [mix] at h; simp [mix,h]
  | cons => rw [mix]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem mix_map (f : α → ℕ) (x y : List α) :
    (mix x y).map (List.map f) = Profiles.shuffle (x.map f) (y.map f) := by
  induction x generalizing y with
  | nil => simp [mix, Profiles.shuffle]
  | cons a x ih =>
    induction y with
    | nil => simp [mix, Profiles.shuffle]
    | cons b y jh =>
      have h := ih (b::y)
      simp only [List.map_cons] at h jh
      rw [mix,List.map_append,List.map_cons,List.map_cons,Profiles.shuffle,←h,←jh]
      simp [Function.comp_def]

theorem mix_separated {L R : α → Prop} (h : ∀ a, L a → R a → False)
    {x y : List α} (hx : ∀ a ∈ x, L a) (hy : ∀ a ∈ y, R a) :
    (mix x y).Nodup ∧ ∀ z ∈ mix x y,
    z.filter (fun a => decide (L a)) = x ∧ z.filter (fun a => decide (R a)) = y := by
  induction x generalizing y with
  | nil =>
    rw [mix]
    exact ⟨by simp,fun z hz => by
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨List.filter_eq_nil_iff.mpr (fun a ha h' => h a (of_decide_eq_true h') (hy a ha)),
        List.filter_eq_self.mpr (fun a ha => decide_eq_true (hy a ha))⟩⟩
  | cons a x ih =>
    induction y with
    | nil =>
      rw [mix]
      exact ⟨by simp,fun z hz => by
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨List.filter_eq_self.mpr (fun b hb => decide_eq_true (hx b hb)),
          List.filter_eq_nil_iff.mpr (fun b hb h' => h b (hx b hb) (of_decide_eq_true h'))⟩⟩
    | cons b y jh =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have h1 := ih (fun c hc => hx c (.tail _ hc)) hy
      have h2 := jh (fun c hc => hy c (.tail _ hc))
      rw [mix]
      constructor
      · rw [List.nodup_append]
        refine ⟨h1.1.map (by simp [Function.Injective]),h2.1.map (by simp [Function.Injective]),?_⟩
        intro z hz hz'
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
        obtain ⟨s,_,he⟩ := List.mem_map.mp hz'
        exact h a ha ((List.cons.inj he).1 ▸ hb)
      intro z hz
      rw [List.mem_append,List.mem_map,List.mem_map] at hz
      rcases hz with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
      · obtain ⟨hl,hr⟩ := h1.2 w hw
        simp [ha,show ¬R a from h a ha,hl,hr]
      · obtain ⟨hl,hr⟩ := h2.2 w hw
        simp [hb,show ¬L b from fun e => h b e hb,hl,hr]

def weave (X Y : List (List α)) := X.flatMap fun x => Y.flatMap (mix x)

theorem weave_map (f : α → ℕ) (X Y : List (List α)) :
    (weave X Y).map (List.map f) = Profiles.interleave (X.map (List.map f))
      (Y.map (List.map f)) := by
  simp only [weave,Profiles.interleave,List.flatMap_map,List.map_flatMap,mix_map]

theorem weave_nodup {L R : α → Prop} (h : ∀ a, L a → R a → False)
    {X Y : List (List α)} (nx : X.Nodup) (ny : Y.Nodup)
    (hx : ∀ x ∈ X, ∀ a ∈ x, L a) (hy : ∀ y ∈ Y, ∀ a ∈ y, R a) :
    (weave X Y).Nodup := by
  unfold weave
  apply flat_nodup nx
  · intro x ex
    apply flat_nodup ny
    · exact fun y ey => (mix_separated h (hx x ex) (hy y ey)).1
    intro y ey w ew z ez ez'
    exact ((mix_separated h (hx x ex) (hy y ey)).2 z ez).2.symm.trans
      ((mix_separated h (hx x ex) (hy w ew)).2 z ez').2
  intro x ex w ew z ez ez'
  obtain ⟨y,ey,hy'⟩ := List.mem_flatMap.mp ez
  obtain ⟨t,et,ht⟩ := List.mem_flatMap.mp ez'
  exact ((mix_separated h (hx x ex) (hy y ey)).2 z hy').1.symm.trans
    ((mix_separated h (hx w ew) (hy t et)).2 z ht).1

end
end AO.Flats
