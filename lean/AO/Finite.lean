import AO.FlagGap
import AO.Result

/-! Every deletion stage uses a loopless cone and has an update site. -/
noncomputable section
open AO.Orientation AO.Estimator
namespace AO.Algorithm
variable {V : Type} [Fintype V] {p n : ℕ} (G : Graph V (Fin p))
  (hg : Simple G) (hp : 0 < p) (hn : Fintype.card V = n+1)
  
omit [Fintype V] in
include hg in
lemma loopless_stage (i : Fin p) : Loopless (H G i) :=
  loopless_cone _ (Profiles.loopless_insert _ (B_loopless G hg.1 _) (hg.1 i))

include hg hp hn in
lemma sites_exist : Nonempty (Fin (n+1-1)) := by
  have := vertices G hg.1 hp
  exact ⟨⟨0,by omega⟩⟩

end AO.Algorithm
