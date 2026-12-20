import AO.Schedule

/-! The correction is zero unless the first flat is the selected singleton. -/
noncomputable section
open scoped Classical
open AO.Profiles AO.Flats
namespace AO.Input

variable {p n : ℕ} {E : Type} [Fintype E] (G : Input E p n)

def X (i : Fin p) (z : G.State i) : ℝ :=
  if z.val (0 : Fin (n+1)).succ = {G.label i} then correction (profile z).dropLast else 0

end AO.Input
