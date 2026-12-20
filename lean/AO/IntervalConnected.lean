import AO.IntervalExchange

/-! Connectivity by bringing the next desired element down one level at a
time, without changing the already matched levels. -/
noncomputable section
namespace AO.Flats.Interval
open Classical Finset

variable {E : Type} [Fintype E] {G : Minor E} {n : ℕ}

def slide (x : Flag G n) (i : Fin (n-1)) (U : Finset E) (k : Fin (n+1)) :=
  if k.val = i.val+1 then U else x.val k

theorem slide_valid (x : Flag G n) (i : Fin (n-1)) (U : Finset E)
    (h : Step G (low x i) U) (h' : Step G U (high x i)) :
    Valid G (slide x i U) := by
  refine ⟨by simp [slide,x.property.1],?_,?_⟩
  · rw [slide,if_neg (by simp; omega),x.property.2.1]
  intro k
  change Step G (slide x i U k.castSucc) (slide x i U k.succ)
  by_cases hk : k.val = i.val
  · rw [show k = left i from Fin.ext hk]
    simpa [slide,left,low] using h
  by_cases hk' : k.val = i.val+1
  · rw [show k = right i from Fin.ext hk']
    simpa [slide,right,high] using h'
  simp only [slide,show k.castSucc.val = k.val by rfl,Fin.val_succ,if_neg hk',
    Nat.succ.injEq,if_neg hk]
  exact x.property.2.2 k

theorem bring_one (hg : Loopless G) (x : Flag G n) (i : Fin (n-1))
    {e : E} (he : e ∉ mid x i) (he' : e ∈ high x i) :
    ∃ y : Flag G n, obs i y = obs i x ∧ e ∈ mid y i := by
  let U := close G (insert e (low x i))
  have h : Step G (low x i) U := ⟨e,fun he0 => he ((low_mid x i).sub he0),rfl⟩
  have hsub : U ⊆ high x i := close_insert_sub (mid_high x i).closed
    ((low_mid x i).sub.trans (mid_high x i).sub) he'
  have h' := (low_mid x i).diamond (mid_high x i) (flat_closed hg _ _) h hsub
  refine ⟨⟨_,slide_valid x i U h h'⟩,(obs_iff _ _ _).mpr ?_,?_⟩
  · intro k hk
    exact if_neg hk
  · change e ∈ slide x i U (left i).succ
    rw [slide,if_pos (show (left i).succ.val = i.val+1 from rfl)]
    exact subset_close G _ (mem_insert_self _ _)

def agrees (r : ℕ) (x y : Flag G n) :=
  ∀ k : Fin (n+1), k.val ≤ r → x.val k = y.val k

variable (hg : Loopless G) (f : Flag G n → ℝ)
  (h : ∀ (i : Fin (n-1)) x y, obs i x = obs i y → f x = f y)

include hg h in
lemma bring (l : Fin n) (e : E) (k : Fin (n+1)) (x : Flag G n)
    (hl : l.val < k.val) (he : e ∈ x.val k) :
    ∃ y : Flag G n, f y = f x ∧ agrees l.val y x ∧ e ∈ y.val l.succ := by
  induction k using Fin.induction generalizing x with
  | zero => simp at hl
  | succ k ih =>
    by_cases heq : l = k
    · subst k; exact ⟨x,rfl,fun _ _ => rfl,he⟩
    have hlt : l.val < k.val := by
      have hn : l.val ≠ k.val := fun e => heq (Fin.ext e)
      simp at hl
      omega
    by_cases hea : e ∈ x.val k.castSucc
    · exact ih x hlt hea
    let i : Fin (n-1) := ⟨k.val-1,by omega⟩
    have heki : k.val = i.val+1 := by dsimp [i]; omega
    have he1 : (left i).succ = k.castSucc := Fin.ext heki.symm
    have he2 : (right i).succ = k.succ := Fin.ext (congrArg Nat.succ heki.symm)
    obtain ⟨w,hw,hwe⟩ := bring_one hg x i (e := e) (by rwa [mid,he1]) (by rwa [high,he2])
    rw [mid,he1] at hwe
    obtain ⟨y,hy,hy',hy''⟩ := ih w hlt hwe
    refine ⟨y,hy.trans (h i _ _ hw),?_,hy''⟩
    intro j hj
    exact (hy' j hj).trans (obs_eq hw j (by omega))

include hg h in
lemma match_prefix (x y : Flag G n) (r : ℕ) (hr : r ≤ n) :
    ∃ w : Flag G n, f w = f x ∧ agrees r w y := by
  induction r with
  | zero =>
    refine ⟨x,rfl,?_⟩
    intro k hk
    rw [show k = 0 from Fin.ext (Nat.eq_zero_of_le_zero hk)]
    exact x.property.1.trans y.property.1.symm
  | succ r ih =>
    obtain ⟨w,hw,hw'⟩ := ih (by omega)
    let l : Fin n := ⟨r,by omega⟩
    obtain ⟨e,he,hye⟩ := y.property.2.2 l
    obtain ⟨u,hu,hu',hue⟩ := bring hg f h l e (Fin.last n) w
      (by simp [l]; omega) (by rw [w.property.2.1]; exact level_sub y l.succ (by rw [hye]; exact subset_close _ _ (mem_insert_self _ _)))
    refine ⟨u,hu.trans hw,?_⟩
    have heq (k : Fin (n+1)) (hk : k.val ≤ r) := (hu' k hk).trans (hw' k hk)
    intro k hk
    by_cases hkr : k.val ≤ r
    · exact heq k hkr
    rw [show k = l.succ from Fin.ext (by simp [l]; omega),hye,← heq l.castSucc le_rfl]
    have hs : Step G (u.val l.castSucc) (u.val l.succ) := u.property.2.2 _
    exact hs.gen (flat_closed hg _ _) (by rwa [heq _ le_rfl]) hue

include hg h in
theorem connected (x y : Flag G n) : f x = f y := by
  obtain ⟨w,hw,hwy⟩ := match_prefix hg f h x y n le_rfl
  have e : w = y := Subtype.ext (funext fun k => hwy k (Nat.lt_succ_iff.mp k.isLt))
  exact hw.symm.trans (congrArg f e)

end AO.Flats.Interval
