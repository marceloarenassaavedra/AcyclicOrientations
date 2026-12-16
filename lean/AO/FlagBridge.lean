import AO.LayerEnum

/-!
# Equivalence of actual flags with the recursive profile indices

Each profile position represents exactly one flag of edge flats. Equal
profiles at distinct positions therefore retain their intended multiplicity.
-/
namespace AO.Flats
noncomputable section
open Classical Finset AO.Orientation AO.Profiles
variable {V E : Type} [Fintype E] (G : Graph V E) {n : ℕ}

def Starts (F : Fin (n+1) → Finset E) := F 0 = ∅ ∧
  ∀ i : Fin n, ∃ e ∉ F i.castSucc, F i.succ = close G (insert e (F i.castSucc))

def layers (F : Fin (n+1) → Finset E) :=
  (List.ofFn (fun i : Fin n => F i.succ \ F i.castSucc)).reverse

omit [Fintype E] in
theorem layers_last (F : Fin (n+1+1) → Finset E) :
    layers F = (F (Fin.last (n+1)) \ F (Fin.last n).castSucc) ::
      layers (fun i : Fin (n+1) => F i.castSucc) := by
  rw [layers,List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.reverse_singleton,
    List.singleton_append]
  rfl

theorem layers_run {F : Fin (n+1) → Finset E} (hf : Starts G F) :
    Runs G (layers F) ∧ total (layers F) = F (Fin.last n) := by
  induction n with
  | zero => simp [layers,Runs,total,hf.1]
  | succ n ih =>
    let H (i : Fin (n+1)) := F i.castSucc
    have hi := ih (F := H) ⟨hf.1,fun i => hf.2 i.castSucc⟩
    obtain ⟨e,he,eq⟩ := hf.2 (Fin.last n)
    change F (Fin.last (n+1)) = close G (insert e (H (Fin.last n))) at eq
    rw [layers_last]
    have heq : F (Fin.last (n+1)) \ F (Fin.last n).castSucc =
        close G (insert e (total (layers H))) \ total (layers H) := by
      rw [hi.2,eq]
    rw [Runs]
    exact ⟨⟨hi.1,e,by rw [hi.2]; exact he,heq⟩,
      (run_total G heq).trans (by rw [hi.2,eq])⟩

theorem from_run {z : List (Finset E)} (hz : Runs G z) (hl : z.length = n) :
    ∃ F : Fin (n+1) → Finset E, Starts G F ∧ layers F = z := by
  induction z generalizing n with
  | nil =>
    subst n
    exact ⟨fun _ => ∅,⟨rfl,fun i => Fin.elim0 i⟩,by simp [layers]⟩
  | cons a z ih =>
    subst n
    rw [Runs] at hz
    obtain ⟨hr,e,he,ha⟩ := hz
    obtain ⟨F,hf,rfl'⟩ := ih hr rfl
    have ht := (layers_run G hf).2
    rw [rfl'] at ht
    let H : Fin (z.length+1+1) → Finset E := Fin.snoc F (close G (insert e (total z)))
    have hi (i : Fin (z.length+1)) : H i.castSucc = F i := Fin.snoc_castSucc _ _ _
    have hl : H (Fin.last (z.length+1)) = close G (insert e (total z)) := Fin.snoc_last _ _
    refine ⟨H,⟨(hi 0).trans hf.1,?_⟩,?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        refine ⟨e,?_,?_⟩
        · rw [hi,←ht]; exact he
        · rw [show (Fin.last z.length).succ = Fin.last (z.length+1) from rfl,hl,hi,←ht]
      | cast i =>
        rw [Fin.succ_castSucc,hi,hi]
        exact hf.2 i
    · rw [layers_last,hl,hi,←ht,←ha,show (fun i => H i.castSucc) = F from funext hi,rfl']

theorem layers_injective : Function.Injective (fun x : Flag G n => layers x.val) := by
  intro x y h
  have hp := List.ofFn_injective (List.reverse_injective h)
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact x.property.1.trans y.property.1.symm
  | succ i ih =>
    have he : x.val i.succ \ x.val i.castSucc = y.val i.succ \ y.val i.castSucc := congrFun hp i
    exact (sdiff_union_of_subset (level_lt x i).1).symm.trans (by
      rw [he,ih,sdiff_union_of_subset (level_lt y i).1])

theorem layers_profile (x : Flag G n) : (layers x.val).map Finset.card = profile x := by
  rw [layers,List.map_reverse,List.map_ofFn]
  rfl

theorem full_iff {S : Set V} (hc : Conn G S) (he : edges G S = univ)
    (z : List (Finset E)) (hl : z.length = n) :
    Full G S z ↔ ∃ x : Flag G n, layers x.val = z := by
  constructor
  · rintro ⟨_,hz,ht⟩
    obtain ⟨F,hf,rfl⟩ := from_run G hz hl
    exact ⟨⟨F,hf.1,(layers_run G hf).2.symm.trans (ht.trans he),hf.2⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    have h := layers_run G (F := x.val) ⟨x.property.1,x.property.2.2⟩
    exact ⟨hc,h.1,h.2.trans (x.property.2.1.trans he.symm)⟩

theorem catalog_equiv {S : Set V} (hc : Conn G S) (he : edges G S = univ)
    {X : Layers E} {l : List (List ℕ)} (hs : Sizes X = l)
    (hx : Catalog G S X) (hl : ∀ a ∈ l, a.length = n) :
    ∃ f : Fin l.length ≃ Flag G n, ∀ i, profile (f i) = l.get i := by
  subst l
  have h (i : Fin X.length) : ∃ x : Flag G n, layers x.val = X.get i := by
    have hi := List.get_mem X i
    have hv : (X.get i).length = n := by
      simpa only [List.length_map] using
        hl _ (List.mem_map.mpr ⟨_,hi,rfl⟩)
    exact (full_iff G hc he _ hv).mp ((hx.2 _).mp hi)
  choose f hf using h
  have bij : Function.Bijective f := by
    constructor
    · intro i j hij
      apply List.nodup_iff_injective_get.mp hx.1
      rw [←hf,←hf,hij]
    · intro x
      have hm : layers x.val ∈ X := (hx.2 _).mpr
        ((full_iff G hc he _ (n := n) (by simp [layers])).mpr ⟨x,rfl⟩)
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
      exact ⟨i,layers_injective G ((hf i).trans hi)⟩
  refine ⟨(finCongr (show (Sizes X).length = X.length from List.length_map _ _)).trans
    (Equiv.ofBijective f bij),?_⟩
  intro i
  rw [← layers_profile]
  change (layers (f _).val).map _ = (X.map (List.map Finset.card)).get i
  rw [hf,List.get_eq_getElem,List.get_eq_getElem,List.getElem_map]
  rfl

variable [Fintype V]

/-- Rigorous identification of recursive profile positions with actual graphical flags. -/
theorem flag_equiv (hg : Loopless G) (avoid : V) (d : ℕ)
    {S : Set V} {u : V} (hu : u ∈ S) (he : edgeCount G S ≤ d) (hc : Conn G S)
    (hall : edges G S = univ) (hn : S.ncard = n+1) :
    ∃ f : Fin (profiles G avoid d S u).length ≃ Flag G n,
      ∀ i, profile (f i) = (profiles G avoid d S u).get i := by
  refine catalog_equiv G hc hall (enumerate_sizes G avoid d S u)
    (enumerate_catalog G hg avoid d hu he) ?_
  intro a ha
  exact Nat.succ.inj (((profiles_ok G avoid d hu he ha).2.2).trans hn)

end
end AO.Flats
