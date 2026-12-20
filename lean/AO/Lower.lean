import AO.LowerTransport
import AO.LowerRankFlags
import Mathlib.Data.Nat.Prime.Infinite

/-! No bound depending on rank alone. The walk and the inverse-gap
inequality here are the same as in the positive result. -/

open scoped Classical
open Finset AO.Chain

namespace AO.Lower
/-- For every prime q there is a simple rank-four matroid with q² + 2
elements on which the weighted flag chain violates the Poincaré
inequality with constant q. For each integer t ≤ q/2 some starting
flag has total variation distance strictly greater than 1/4. -/
theorem rank_four_lower (n : ℕ) (hn : n.Prime) :
    ∃ (E : Type) (_ : Fintype E) (G : Minor E),
      G.top = univ ∧ G.top.card = n^2+2 ∧ G.mat.rk G.top = 4 ∧
      Flats.Loopless G ∧ (∀ x y : E, x ≠ y → G.mat.rk {x,y} = 2) ∧
      ∃ _ : Nonempty (Flats.Flag G 4),
        let μ := Flats.prob G 4
        let P := heat μ Flats.obs
        ¬Gap μ P n ∧ ∀ t : ℕ, 2*t ≤ n → ∃ x, 1/4 < tv μ (Chain.dist P x t) := by
  letI : Fact n.Prime := ⟨hn⟩
  let K := ZMod n
  have h : q K = n := ZMod.card _
  letI : Nonempty (Flats.Flag (actual K) 4) :=
    Nonempty.map (flagEquiv K) (flags_exist (K := K))
  refine ⟨Point K, inferInstance, actual K, actual_top K, ?_, actual_rank K,
    actual_loopless K, ?_, inferInstance, ?_⟩
  · rw [actual_top,card_univ,nPoints,h]
  · intro x y hxy
    convert actual_pair K x y hxy using 2
    ext z
    simp
  · simpa only [h] using rank_lower (flagEquiv K) equip_weight equip_obs

/-- Every proposed rank-based time bound fails for a simple matroid
of rank four, even at tolerance 1/4. -/
theorem no_rank_bound (B : ℕ → ℕ) :
    ∃ (E : Type) (_ : Fintype E) (G : Minor E),
      G.mat.rk G.top = 4 ∧ Flats.Loopless G ∧
      (∀ x y : E, x ≠ y → G.mat.rk {x,y} = 2) ∧
      ∃ _ : Nonempty (Flats.Flag G 4),
        let μ := Flats.prob G 4
        let P := heat μ Flats.obs
        ∀ t : ℕ, t ≤ B (G.mat.rk G.top) → ∃ x, 1/4 < tv μ (Chain.dist P x t) := by
  obtain ⟨n,h,hn⟩ := Nat.exists_infinite_primes (2 * B 4)
  obtain ⟨E,inst,G,_,_,hr,hl,hp,ne,_,hs⟩ := rank_four_lower n hn
  refine ⟨E,inst,G,hr,hl,hp,ne,?_⟩
  intro μ P t ht
  apply hs t
  rw [hr] at ht
  omega

end AO.Lower
