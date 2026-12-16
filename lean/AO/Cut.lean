import AO.Rooted
import Mathlib.Tactic.FieldSimp

/-!
# Root-free cut recurrence

For an edge with endpoints u, v, in an orientation rooted at u, take the
vertices reachable from v. This side of the cut is rooted at v and receives
every crossing edge. Restriction and reassembly are inverse. Exchanging the
sides gives root invariance, and averaging over edges gives the recurrence.
-/

noncomputable section
open Classical Relation
namespace AO.Orientation

variable {V E : Type*} (G : Graph V E)
variable {S W : Set V} {s t : E → Bool} {x y u v : V}

theorem loopless_cone (h : Loopless G) : Loopless (cone G) := by
  rintro (e|z)
  · exact fun he => h e (Option.some.inj he)
  · exact nofun

theorem edgeCount_split [Fintype E] (hWS : W ⊆ S) :
    edgeCount G S = crossCount G S W + (edgeCount G (S \ W) + edgeCount G W) := by
  simp only [edgeCount,crossCount,Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : Inside G W e
  · have hS : Inside G S e := ⟨hWS h.1,hWS h.2⟩
    have hd : ¬Inside G (S \ W) e := fun h' => h'.1.2 h.1
    simp [h,hS,hd]
  · by_cases hd : Inside G (S \ W) e
    · have hS : Inside G S e := ⟨hd.1.1,hd.2.1⟩
      simp [h,hS,hd]
    · simp [h,hd]

theorem Z_zero_edges [Fintype E] (he : edgeCount G S = 0) :
    Z G S u = if S = {u} then 1 else 0 := by
  have hn (e : E) : ¬Inside G S e := fun h =>
    (Fintype.card_eq_zero_iff.mp he).false ⟨e,h⟩
  have hp (t : E → Bool) : Rooted G S u t ↔ S = {u} ∧ t = (fun _ => false) := by
    constructor
    · intro h
      refine ⟨Set.ext fun z => ⟨fun hz => ?_,fun hz => ?_⟩,funext fun e => h.norm e (hn e)⟩
      · cases h.reach z hz with
        | refl => rfl
        | tail _ ha =>
          obtain ⟨hx,hy,e,rfl,rfl⟩ := ha
          exact (hn e ((inside_iff G S t e).mpr ⟨hx,hy⟩)).elim
      · rw [Set.mem_singleton_iff] at hz
        exact hz.symm ▸ h.mem
    · rintro ⟨rfl,rfl⟩
      refine ⟨rfl, fun _ _ => rfl, ⟨fun _ => 0, ?_⟩,?_⟩
      · rintro _ _ ⟨ha,hb,e,rfl,rfl⟩
        exact (hn e ((inside_iff G _ (fun _ => false) e).mpr ⟨ha,hb⟩)).elim
      · intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
  unfold Z Obj
  rw [Fintype.card_subtype,Finset.card_filter]
  simp only [hp]
  by_cases h : S = {u} <;> simp [h]

end AO.Orientation
