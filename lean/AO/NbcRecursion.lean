import AO.Flats
import AO.NbcCount

/-!
# A recurrence over the hyperplanes of a restriction

For each element, toggling it cancels the signed sum over the sets that
span after it is added. The nonspanning terms partition according to the
hyperplane they span. Averaging this identity gives the last flag weight.
-/
noncomputable section
open scoped Classical
open Finset AO.Flats
namespace AO.Nbc

variable {E : Type} (G : Minor E)

def below (S : Finset E) := S.powerset.filter fun H =>
  close G H = H ∧ G.mat.rk S = G.mat.rk H + 1

lemma mem_below {H S : Finset E} : H ∈ below G S ↔
    H ⊆ S ∧ close G H = H ∧ G.mat.rk S = G.mat.rk H + 1 := by
  simp only [below,mem_filter,mem_powerset]

lemma spans_flat {S T : Finset E} (hs : S ⊆ G.top) (hc : close G S = S)
    (ht : T ⊆ S) (hr : G.mat.rk T = G.mat.rk S) : close G T = S := by
  refine Subset.antisymm ((close_mono G ht).trans hc.le) ?_
  intro x hx
  refine (mem_close G (ht.trans hs)).mpr ⟨hs hx,?_⟩
  exact le_antisymm ((G.mat.mono (insert_subset hx ht)).trans_eq hr.symm) (G.mat.ins _ _)

lemma jump {T : Finset E} {e : E} (ht : T ⊆ G.top) (he : e ∈ G.top)
    (hn : e ∉ close G T) : G.mat.rk (insert e T) = G.mat.rk T + 1 := by
  have hne : G.mat.rk (insert e T) ≠ G.mat.rk T :=
    fun h => hn ((mem_close G ht).mpr ⟨he,h⟩)
  have := G.mat.step e T
  have := G.mat.ins e T
  omega

private def almost (S : Finset E) (e : E) := S.powerset.filter fun T =>
  G.mat.rk (insert e T) = G.mat.rk S ∧ G.mat.rk T ≠ G.mat.rk S

private lemma fibre {S H : Finset E} {e : E} (hs : S ⊆ G.top) (he : e ∈ S)
    (hh : H ∈ below G S) (hne : e ∉ H) :
    (almost G S e).filter (fun T => close G T = H) =
      H.powerset.filter (fun T => G.mat.rk T = G.mat.rk H) := by
  obtain ⟨hs',hc',hr'⟩ := (mem_below G).mp hh
  ext T
  simp only [almost,mem_filter,mem_powerset]
  constructor
  · rintro ⟨_,ht⟩
    exact ⟨(subset_close G T).trans ht.le,(rk_close G T).symm.trans (congrArg G.mat.rk ht)⟩
  · rintro ⟨ht,hr⟩
    have htc := spans_flat G (hs'.trans hs) hc' ht hr
    have hi := jump G ((ht.trans hs').trans hs) (hs he) (by rwa [htc])
    exact ⟨⟨ht.trans hs',by omega,by omega⟩,htc⟩

private lemma fixed {S : Finset E} {e : E} (hs : S ⊆ G.top) (hc : close G S = S)
    (he : e ∈ S) :
    G.mat.b S = ∑ H ∈ below G S, if e ∉ H then G.mat.b H else 0 := by
  let D := S.powerset.filter fun T => G.mat.rk (insert e T) = G.mat.rk S
  let W := (below G S).filter fun H => e ∉ H
  have hn : (∑ T ∈ D, (-1 : ℝ)^T.card) = 0 :=
    toggle he _ (by intro T; rw [insert_idem])
  have eq := sum_filter_add_sum_filter_not D (fun T => G.mat.rk T = G.mat.rk S)
    (fun T => (-1 : ℝ)^T.card)
  have hd : D.filter (fun T => G.mat.rk T = G.mat.rk S) =
      S.powerset.filter (fun T => G.mat.rk T = G.mat.rk S) := by
    ext T
    simp only [D,mem_filter,mem_powerset]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    exact le_antisymm (G.mat.mono (insert_subset he h.1)) (h.2.ge.trans (G.mat.ins _ _))
  have ha : D.filter (fun T => ¬ G.mat.rk T = G.mat.rk S) = almost G S e := by
    rw [almost]; exact filter_filter _ _ _
  rw [hd,ha,hn] at eq
  have hmap : ∀ T ∈ almost G S e, close G T ∈ W := by
    intro T ht
    obtain ⟨ht',hr,hne⟩ := mem_filter.mp ht
    have hts := mem_powerset.mp ht'
    have := G.mat.step e T
    have := G.mat.ins e T
    refine mem_filter.mpr ⟨(mem_below G).mpr
      ⟨(close_mono G hts).trans hc.le,close_idem _ _,?_⟩,?_⟩
    · rw [rk_close]; omega
    · intro hm
      exact hne (((mem_close G (hts.trans hs)).mp hm).2.symm.trans hr)
  rw [Rank.b,← sum_filter,eq_neg_of_add_eq_zero_left eq,
    ← sum_fiberwise_of_maps_to hmap,← sum_filter,← sum_neg_distrib,mul_sum]
  apply sum_congr rfl
  intro H hH
  obtain ⟨hh,he'⟩ := mem_filter.mp hH
  rw [fibre G hs he hh he',Rank.b,← sum_filter,((mem_below G).mp hh).2.2,pow_succ]
  ring

theorem recurrence {S : Finset E} (hs : S ⊆ G.top) (hc : close G S = S)
    (hne : S.Nonempty) :
    G.mat.b S = ∑ H ∈ below G S, ((S \ H).card : ℝ) / S.card * G.mat.b H := by
  have hsum := sum_congr (s₁ := S) rfl (fun _ he => fixed G hs hc he)
  rw [sum_const,nsmul_eq_mul,sum_comm] at hsum
  have hp : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  apply (mul_right_inj' hp.ne').mp
  rw [hsum,mul_sum]
  apply sum_congr rfl
  intro H _
  have heq : S.filter (fun e => e ∉ H) = S \ H := by ext; simp
  rw [← sum_filter,heq,sum_const,nsmul_eq_mul]
  field_simp

end AO.Nbc
