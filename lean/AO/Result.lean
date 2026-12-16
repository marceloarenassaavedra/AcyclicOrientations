import AO.ConeLayers
import AO.FlagBridge
import AO.Algorithm
import AO.Star

/-! Normalization of weighted graphical flags on both cones. -/
noncomputable section
open scoped Classical
open AO.Orientation AO.Flats AO.Profiles AO.Estimator AO.Sampling
namespace AO.Algorithm

variable {V E : Type} [Fintype V] [Fintype E] {p n : ℕ}

lemma total_flags (G : Graph V E) (hg : Loopless G) (avoid : V)
    {S : Set V} {u : V} (hu : u ∈ S) (hc : Conn G S)
    (he : edges G S = Finset.univ) (hn : S.ncard = n+1) :
    (∑ z : Flag G n, weight (profile z)) = (Orientation.Z G S u : ℝ) := by
  obtain ⟨f,hf⟩ := flag_equiv G hg avoid _ hu le_rfl hc he hn
  rw [← Equiv.sum_comp f (fun z => weight (profile z))]
  simp_rw [hf]
  rw [Z_get, total G avoid hg _ hu le_rfl]

variable (G : Graph V (Fin p)) (hg : Simple G) (hn : Fintype.card V = n+1)

include hg hn in
theorem totals : Totals G n := by
  constructor
  · intro i
    have hgi := loopless_insert _ (B_loopless G hg.1 i) (hg.1 i)
    have hcard : (Set.univ : Set (Option V)).ncard = n+1+1 := by
      simp [Set.ncard_univ,Nat.card_eq_fintype_card,hn]
    rw [total_flags (H G i) (loopless_cone _ hgi) none (Set.mem_univ none)
      (conn_cone _) (edges_all _) hcard,cone_identity]
  · intro i
    have hci := loopless_ccone _ (contract_B_loopless G hg i)
    have hcard := (ncard_contract (G.tail i)).trans hn
    have hr : none ∈ (Set.univ \ {some (G.tail i)}) := by simp
    rw [total_flags (K G i) hci none hr (conn_contract _ (hg.1 i))
      (edges_contract _ (hg.1 i)) hcard, Z_contracted_cone _ (hg.1 i)]

def initial (hg : Simple G) (hn : Fintype.card V = n+1) (i : Fin p) : State G n i :=
  Star.flag _ (Fintype.equivFinOfCardEq hn) (loopless_insert _ (B_loopless G hg.1 i) (hg.1 i))

def targetLaw (hg : Simple G) (hn : Fintype.card V = n+1) (i : Fin p) :=
  π G hg (totals G hg hn) i

end AO.Algorithm
