import AO.DiscreteAdjacent
import AO.DirectCompare
import AO.GraphicConnected

/-! The discrete spectral bound for loopless graphical matroids.
Only nonemptiness of the flag space and rank at least two are needed.
The inverse gap of the original random-site heat bath is at most
16 (r-1) m³. -/
noncomputable section
open scoped Classical
open AO.Orientation AO.Flats
namespace AO.Discrete
variable {V E : Type} [Fintype E] {G : Graph V E} {r : ℕ} [Nonempty (Flag G r)]

theorem paired (hg : Loopless G) : Direct.Adjacent G r :=
  fun f i j h => adjacent i j hg f h

theorem flag_gap (hg : Loopless G) (hr : 2 ≤ r) :
    Chain.Gap (prob G r) (Chain.heat (prob G r) obs)
      (16 * (Fintype.card E : ℝ)^3 * (r-1:ℕ)) := by
  simpa only [Fintype.card_fin] using Direct.direct_gap hr (Graphic.connected hg) (paired hg)

end AO.Discrete
