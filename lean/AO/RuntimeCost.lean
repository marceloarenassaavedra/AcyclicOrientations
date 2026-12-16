import AO.RuntimeDraw
import AO.ChainEstimator

/-! Static counts for a bounded-width integer RAM. Inputs are vertex/edge
orders, incidence indices, inverse accuracy a and fair bits. All iteration
counts use natural arithmetic. A charged word instruction has price
32*(w+1)^2, including multiplication and division. In the separate dynamic
counts the actual scanned-list sizes replace their instance-wise upper bounds.
This model is independent of the complexity of evaluating Lean's proof terms. -/

open Finset AO.Algorithm.Arithmetic AO.Profiles
namespace AO.Runtime

/-- Seed via vertex-pair/edge tests, table pivots and a final edge scan. -/
def closeOps (v m : ℕ) := 16 * (v^2*(m+1) + v^3 + m + 1)

/-- Attempt all ordered pairs at each site. Retain z successes before
deduplication and compare their (r+1)-by-m incidence tables pairwise. -/
def probes (r m : ℕ) := (r-1) * m^2
def cells (r m : ℕ) := (r+1)*(m+1)
def scanOps (v r m z : ℕ) :=
  probes r m * (2 * closeOps v m + 16*cells r m) +
    (z+1)^2 * (8*cells r m) + 16*(v+r+m+1)

/-- One site numerator by equality of observations, computing layer sizes,
suffix sums, products of factors, factorial, division and multiplication. -/
def ticketOps (r m : ℕ) := 32*(cells r m + r^2 + m + 1)

/-- Direct evaluation of the denominator at a site without memoization. -/
def siteOps (r m s : ℕ) := 1 + s * (ticketOps r m + 2)
def baseOps (r m s : ℕ) := 1 + (r-1) * (siteOps r m s + 2)
def numOps (r m s : ℕ) :=
  1 + (r-1) * (ticketOps r m + baseOps r m s + siteOps r m s + 6)
def prefOps (r m s : ℕ) := 1 + s * (numOps r m s + 4)
def thresholdOps (r m s : ℕ) := prefOps r m s + baseOps r m s + 5
def selectOps (r m b s : ℕ) :=
  8*(b+1) + 1 + s * (2*thresholdOps r m s + 8) + 4*cells r m

def updateOps (r m b : ℕ) :=
  scanOps (r+1) r m (probes r m) + selectOps r m b ((r-1)*m)

/-- Work to construct the star and encode a single observation over the
common factorial denominator. The estimator uses factorial (r+p)!. -/
def initOps (r m : ℕ) := 32*cells r m
def obsOps (p r : ℕ) := ticketOps r (r+p) + 4
def repOps (p r m a : ℕ) :=
  initOps r m + rounds p r m a * updateOps r m (digits p r m a) + obsOps p r
def stageOps (p r m a : ℕ) :=
  128 + 16*(m+r+1) + restarts p r a * repOps p r m a

/-- Word width includes all loop bounds, a row denominator and a shifted
prefix, exact output integers and scratch space. -/
def width (p r m a : ℕ) :=
  4 * (r+p+m+a+2 + probes r m + cells r m + rounds p r m a + digits p r m a +
    restarts p r a + rowBits m (r-1) + resultBits p r (restarts p r a))

def charge (w : ℕ) := 32*(w+1)^2
def stageCost (p r m a : ℕ) := charge (width p r m a) * stageOps p r m a

/-- Pairwise input deduplication, detection of loops, cone indexing,
product of p pairs and return of two integers; P is the input edge count. -/
def totalCost (P r a : ℕ) :=
  charge (width P r (r+P) a) * (128 * (P+r+a+2)^2)
def poly (P r a : ℕ) := totalCost P r a + P * stageCost P r (r+P) a

theorem select_mono {r m b b' s s' : ℕ} (hb : b ≤ b') (hs : s ≤ s') :
    selectOps r m b s ≤ selectOps r m b' s' := by
  unfold selectOps thresholdOps prefOps numOps baseOps siteOps
  gcongr

theorem step_mono {p p' r m m' a : ℕ} (hp : p ≤ p') (hm : m ≤ m') :
    updateOps r m (digits p r m a) ≤ updateOps r m' (digits p' r m' a) := by
  unfold updateOps scanOps probes closeOps selectOps thresholdOps prefOps numOps baseOps
    siteOps ticketOps cells digits rounds inverseTol factor
  gcongr

theorem width_mono {p p' r m m' a : ℕ} (hp : p ≤ p') (hm : m ≤ m') :
    width p r m a ≤ width p' r m' a := by
  unfold width resultBits stageBits rowBits probes cells digits rounds restarts inverseTol factor
  gcongr

theorem stage_mono {p p' r m m' a : ℕ} (hp : p ≤ p') (hm : m ≤ m') :
    stageCost p r m a ≤ stageCost p' r m' a := by
  have h1 := width_mono (r:=r) (a:=a) hp hm
  have h2 := step_mono (r:=r) (a:=a) hp hm
  have ht : rounds p r m a ≤ rounds p' r m' a := by
    unfold rounds factor inverseTol
    gcongr
  unfold stageCost charge stageOps repOps initOps obsOps ticketOps cells restarts
  gcongr

theorem total_bound {P p r a : ℕ} (hp : p ≤ P) (m : Fin p → ℕ) (hm : ∀ i, m i ≤ r+p) :
    totalCost P r a + ∑ i, stageCost p r (m i) a ≤ poly P r a := by
  unfold poly
  apply Nat.add_le_add_left
  refine le_trans (sum_le_sum (s:=univ) (fun i _ =>
    stage_mono (r:=r) (a:=a) hp ((hm i).trans (Nat.add_le_add_left hp r)))) ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hp


private abbrev Args := ℕ × ℕ × ℕ
private def span (x : Args) := x.1 + x.2.1 + x.2.2 + 2
private def Growth (f : Args → ℕ) := ∃ d : ℕ, ∀ x, f x ≤ span x ^ d

private lemma span_large (x : Args) : 2 ≤ span x := by unfold span; omega

private lemma Growth.small {f : Args → ℕ} (h : ∀ x, f x ≤ span x) : Growth f :=
  ⟨1,by simpa using h⟩

private lemma Growth.const (n : ℕ) : Growth (fun _ => n) :=
  ⟨n, fun x => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (span_large x) _)⟩

private lemma Growth.add {f g : Args → ℕ} (hf : Growth f) (hg : Growth g) :
    Growth (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun x => ?_⟩
  have hh := span_large x
  have hp : 0 < span x := by omega
  have h := Nat.add_le_add ((ha x).trans (Nat.pow_le_pow_right hp (Nat.le_add_right a b)))
    ((hb x).trans (Nat.pow_le_pow_right hp (Nat.le_add_left b a)))
  rw [pow_succ]
  exact h.trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hh)

private lemma Growth.mul {f g : Args → ℕ} (hf : Growth f) (hg : Growth g) :
    Growth (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x => by rw [pow_add]; exact Nat.mul_le_mul (ha x) (hb x)⟩

private lemma Growth.pow {f : Args → ℕ} (n : ℕ) (hf : Growth f) :
    Growth (fun x => f x ^ n) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*n,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha x) _⟩

private lemma Growth.pred {f : Args → ℕ} (hf : Growth f) :
    Growth (fun x => f x - 1) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,fun x => (Nat.sub_le _ _).trans (ha x)⟩

private lemma Growth.fst : Growth (fun x : Args => x.1) :=
  Growth.small (by intro x; unfold span; omega)
private lemma Growth.snd : Growth (fun x : Args => x.2.1) :=
  Growth.small (by intro x; unfold span; omega)
private lemma Growth.thd : Growth (fun x : Args => x.2.2) :=
  Growth.small (by intro x; unfold span; omega)


set_option maxHeartbeats 500000 in
theorem poly_degree : ∃ d : ℕ, ∀ P r a, poly P r a ≤ (P+r+a+2)^d := by
  let p : Args → ℕ := fun x => x.1
  let r : Args → ℕ := fun x => x.2.1
  let a : Args → ℕ := fun x => x.2.2
  let m := fun x => r x + p x
  have P : Growth p := .fst
  have R : Growth r := .snd
  have A : Growth a := .thd
  have M : Growth m := R.add P
  have I := R.pred
  have X : Growth (fun z => restarts (p z) (r z) (a z)) :=
    (((Growth.const 16).mul P).mul (R.pow 2)).mul ((((Growth.const 8).mul P).mul A).pow 2)
  have Y : Growth (fun z => inverseTol (p z) (r z) (a z)) :=
    (((Growth.const 16).mul P).mul R).mul A
  have T : Growth (fun z => rounds (p z) (r z) (m z) (a z)) :=
    (((Growth.const 16).mul (M.pow 3)).mul I).mul ((R.mul M).add Y)
  have B : Growth (fun z => digits (p z) (r z) (m z) (a z)) :=
    ((I.mul M).mul T).mul Y
  have c1 := Growth.const 1
  have c2 := Growth.const 2
  have F : Growth (fun z => cells (r z) (m z)) := (R.add c1).mul (M.add c1)
  have Z : Growth (fun z => probes (r z) (m z)) := I.mul (M.pow 2)
  have U : Growth (fun z => rowBits (m z) (r z-1)) :=
    ((M.mul (M.add c1)).add c1).mul I
  have D : Growth (fun z => resultBits (p z) (r z) (restarts (p z) (r z) (a z))) :=
    ((((M.pow 2).add X).add R).add c1).mul (P.add c1)
  have W : Growth (fun z => width (p z) (r z) (m z) (a z)) :=
    (Growth.const 4).mul ((((((((((M.add M).add A).add c2).add Z).add F).add T).add B).add X).add U).add D)
  have C := (Growth.const 32).mul ((W.add c1).pow 2)
  have J : Growth (fun z => ticketOps (r z) (m z)) :=
    (Growth.const 32).mul (((F.add (R.pow 2)).add M).add c1)
  have H := I.mul M
  have S := c1.add (H.mul (J.add c2))
  have L := c1.add (I.mul (S.add c2))
  have N := c1.add (I.mul (((J.add L).add S).add (.const 6)))
  have F0 := c1.add (H.mul (N.add (.const 4)))
  have E := (F0.add L).add (.const 5)
  have sel : Growth (fun z => selectOps (r z) (m z) (digits (p z) (r z) (m z) (a z))
      ((r z - 1) * m z)) :=
    ((((Growth.const 8).mul (B.add c1)).add c1).add
      (H.mul ((c2.mul E).add (.const 8)))).add ((Growth.const 4).mul F)
  have V := R.add c1
  have K : Growth (fun z => closeOps (r z+1) (m z)) :=
    (Growth.const 16).mul (((((V.pow 2).mul (M.add c1)).add (V.pow 3)).add M).add c1)
  have scan : Growth (fun z => scanOps (r z+1) (r z) (m z) (probes (r z) (m z))) :=
    ((Z.mul ((c2.mul K).add ((Growth.const 16).mul F))).add
      (((Z.add c1).pow 2).mul ((Growth.const 8).mul F))).add
      ((Growth.const 16).mul (((V.add R).add M).add c1))
  have rep := (((Growth.const 32).mul F).add (T.mul (scan.add sel))).add (J.add (.const 4))
  have stage := ((Growth.const 128).add ((Growth.const 16).mul ((M.add R).add c1))).add (X.mul rep)
  have pre := (Growth.const 128).mul ((((P.add R).add A).add c2).pow 2)
  have h : Growth (fun z => poly (p z) (r z) (a z)) := (C.mul pre).add (P.mul (C.mul stage))
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun i j k => hd (i,j,k)⟩

end AO.Runtime
