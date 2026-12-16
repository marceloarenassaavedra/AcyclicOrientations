import AO.Flats

/-!
# Enumerating a graphical heat-bath fibre

At a fixed site replace its flat by the closure of the preceding flat
plus one candidate edge. Distinct edges can give the same flat. Images
are finite sets so that this multiplicity is discarded. For a loopless graph
testing just the two neighboring steps suffices for validity.
-/
namespace AO.Flats
noncomputable section
open Classical Finset AO.Orientation

variable {V E : Type} [Fintype E] {G : Graph V E} {n : ℕ}
  (i : Fin (n-1)) (x y : Flag G n)

def middle (e : E) := close G (insert e (x.val (left i).castSucc))

def replacement (e : E) (j : Fin (n+1)) : Finset E :=
  if j.val = i.val+1 then middle i x e else x.val j

def candidates : Finset (Fin (n+1) → Finset E) :=
  (univ.image (replacement i x)).filter (Valid G)

theorem candidate_mem : y.val ∈ candidates i x ↔ obs i y = obs i x := by
  rw [candidates,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨e,_,he⟩,_⟩
    funext j
    simp only [obs,←he,replacement]
    split <;> rfl
  · intro h
    refine ⟨⟨choice y (left i),mem_univ _,?_⟩,y.property⟩
    funext j
    by_cases hj : j.val = i.val+1
    · have hp := obs_eq h (left i).castSucc (by simp [left])
      have hj' : j = (left i).succ := Fin.ext hj
      rw [replacement,if_pos hj,middle,←hp,hj',(choice_spec y (left i)).2]
    · rw [replacement,if_neg hj,obs_eq h j hj]

def fibre : Finset (Flag G n) := univ.filter fun z : Flag G n => obs i z = obs i x

theorem candidates_eq : candidates i x = (fibre i x).image Subtype.val := by
  ext f
  constructor
  · intro h
    let y : Flag G n := ⟨f,(mem_filter.mp h).2⟩
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(candidate_mem i x y).mp h⟩,rfl⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (candidate_mem _ _ _).mpr (mem_filter.mp hz).2

theorem candidates_bound : (candidates i x).card ≤ Fintype.card E :=
  (card_filter_le _ _).trans (card_image_le.trans (card_univ.le))

/-- Test the adjoining edge and a witness for the next step. The test uses
only the two closures for the given ordered pair. -/
def test (e f : E) : Prop :=
  e ∉ x.val (left i).castSucc ∧ f ∉ middle i x e ∧
  x.val (right i).succ = close G (insert f (middle i x e))

theorem valid_iff (hg : Loopless G) (e : E) :
    Valid G (replacement i x e) ↔ ∃ f, test i x e f := by
  have h0 : replacement i x e (left i).castSucc = x.val (left i).castSucc := by
    simp [replacement,left]
  have h1 : replacement i x e (left i).succ = middle i x e := by
    simp [replacement,left]
  have h1' : replacement i x e (right i).castSucc = middle i x e := by
    simp [replacement,right]
  have h2 : replacement i x e (right i).succ = x.val (right i).succ := by
    simp [replacement,right]
  constructor
  · intro hv
    obtain ⟨f,hf,ha⟩ := hv.2.2 (right i)
    rw [h1'] at hf
    rw [h2,h1'] at ha
    refine ⟨f,?_,hf,ha⟩
    intro he
    have h : replacement i x e (left i).castSucc ⊂ replacement i x e (left i).succ :=
      level_lt (G := G) ⟨_,hv⟩ (left i)
    rw [h0,h1,middle,insert_eq_of_mem he,flat_closed hg] at h
    exact h.2 (Finset.Subset.refl _)
  · rintro ⟨f,he,hf,ha⟩
    refine ⟨?_,?_,?_⟩
    · simp [replacement,x.property.1]
    · rw [replacement,if_neg (by simp; omega),x.property.2.1]
    intro j
    by_cases hl : j = left i
    · rw [hl,h0,h1]; exact ⟨e,he,rfl⟩
    by_cases hr : j = right i
    · rw [hr,h1',h2]; exact ⟨f,hf,ha⟩
    have a : j.castSucc.val ≠ i.val+1 := fun h => hr (Fin.ext h)
    have b : j.succ.val ≠ i.val+1 := by
      simp only [Fin.val_succ,ne_eq,Nat.succ.injEq]
      exact fun h => hl (Fin.ext h)
    simp only [replacement,if_neg a,if_neg b]
    exact x.property.2.2 j

/-- Filtering ordered pairs of labels needs at most |E|² trials per site. -/
def trials : Finset (E × E) := (univ : Finset (E × E)).filter fun p => test i x p.1 p.2

theorem trial_budget :
    (trials i x).card ≤ Fintype.card E ^ 2 ∧
    (∑ _p : E × E, (2:ℕ)) = 2 * Fintype.card E ^ 2 := by
  constructor
  · exact (card_filter_le _ _).trans (by simp [Fintype.card_prod,pow_two])
  · simp [Fintype.card_prod,pow_two, Nat.mul_comm]

theorem trial_enum (hg : Loopless G) :
    (trials i x).image (fun p => replacement i x p.1) = candidates i x := by
  ext F
  rw [mem_image,candidates,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨e,f⟩,ht,rfl⟩
    exact ⟨⟨e,mem_univ _,rfl⟩,(valid_iff i x hg e).mpr ⟨f,(mem_filter.mp ht).2⟩⟩
  · rintro ⟨⟨e,_,rfl⟩,hv⟩
    obtain ⟨f,hf⟩ := (valid_iff i x hg e).mp hv
    exact ⟨(e,f),mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩

theorem site_candidates (μ : Chain.Law (Flag G n)) :
    0 < Chain.site μ (obs i) x y ↔ y.val ∈ candidates i x := by
  rw [candidate_mem,Chain.site]
  by_cases h : obs i y = obs i x
  · rw [if_pos h]
    exact iff_of_true (div_pos (μ.pos y) (Chain.mass_pos μ _ x)) h
  · simp [h]

def neighbors : Finset (Fin (n+1) → Finset E) :=
  univ.biUnion (fun j : Fin (n-1) => candidates j x)

theorem heat_candidates (μ : Chain.Law (Flag G n)) :
    0 < Chain.heat μ obs x y ↔ y.val ∈ neighbors x := by
  rw [neighbors,mem_biUnion,Chain.heat]
  constructor
  · intro h
    by_contra! hn
    have hs : ∀ j, Chain.site μ (obs j) x y ≤ 0 := fun j =>
      not_lt.mp fun t => hn j (mem_univ _) ((site_candidates j x y μ).mp t)
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (Finset.sum_nonpos (fun j _ => hs j)) (Nat.cast_nonneg _))) h
  · rintro ⟨j,_,hj⟩
    letI : Nonempty (Fin (n-1)) := ⟨j⟩
    have hp : 0 < (Fintype.card (Fin (n-1)) : ℝ) := by exact_mod_cast Fintype.card_pos
    exact div_pos (Finset.sum_pos' (fun k _ => (Chain.site_reversible μ (obs k)).prob x y)
      ⟨j,mem_univ _,(site_candidates j x y μ).mpr hj⟩) hp

theorem neighbors_bound : (neighbors x).card ≤ (n-1) * Fintype.card E := by
  apply le_trans (Finset.card_biUnion_le)
  refine (Finset.sum_le_sum (fun j _ => candidates_bound j x)).trans ?_
  simp

theorem local_normalize [Nonempty (Flag G n)] :
    Chain.site (prob G n) (obs i) x y =
      (if y.val ∈ candidates i x then localWeight i y else 0) /
        ∑ z ∈ fibre i x, localWeight i z := by
  simp only [site_formula,candidate_mem,fibre,Finset.sum_filter]

/-- A single trial, sharing the value of each of its two closures. -/
def attempt (p : E × E) : Finset (Fin (n+1) → Finset E) :=
  let A := x.val (left i).castSucc
  let B := close G (insert p.1 A)
  let C := close G (insert p.2 B)
  if p.1 ∉ A ∧ p.2 ∉ B ∧ x.val (right i).succ = C then
    {fun j => if j.val = i.val+1 then B else x.val j}
  else ∅

def scan := univ.biUnion (attempt i x)

theorem scan_eq (hg : Loopless G) : scan i x = candidates i x := by
  rw [← trial_enum i x hg]
  ext F
  rw [scan,mem_biUnion,mem_image]
  have h (p : E × E) :
      F ∈ attempt i x p ↔ test i x p.1 p.2 ∧ replacement i x p.1 = F := by
    by_cases hp : test i x p.1 p.2
    · unfold test middle at hp
      simp [attempt,test,middle,replacement,hp,eq_comm]
      rfl
    · unfold test middle at hp
      simp only [attempt,test,middle,hp,if_false,Finset.not_mem_empty,false_and]
  simp only [h,trials,mem_filter,mem_univ,true_and]

def rawWeight (F : Fin (n+1) → Finset E) : ℝ :=
  ((F (left i).succ \ F (left i).castSucc).card : ℝ) *
  (F (right i).succ \ F (right i).castSucc).card / (F (left i).succ).card

/-- One local row, normalized by a sum over the deduplicated scan.
The entire flag space is absent from the right hand side. -/
theorem scanned_row [Nonempty (Flag G n)] (hg : Loopless G) :
    Chain.site (prob G n) (obs i) x y =
      (if y.val ∈ scan i x then rawWeight i y.val else 0) /
        ∑ F ∈ scan i x, rawWeight i F := by
  rw [local_normalize,scan_eq i x hg]
  have he : ∑ F ∈ candidates i x, rawWeight i F = ∑ z ∈ fibre i x, localWeight i z := by
    rw [candidates_eq,Finset.sum_image (Subtype.val_injective.injOn)]
    rfl
  rw [he]
  rfl

end
end AO.Flats
