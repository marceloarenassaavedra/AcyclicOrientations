import AO.Projection
import AO.Delete

/-! Looplessness for the distinguished edge in a deletion stage. -/
open AO.Orientation
namespace AO.Profiles

variable {V E : Type} (G : Graph V E) {u v : V}
lemma loopless_insert (hg : Loopless G) (hne : u ≠ v) : Loopless (insertEdge G u v) := by
  rintro (_|e)
  · exact hne
  · exact hg e

end AO.Profiles
