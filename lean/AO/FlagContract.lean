import AO.Flats
import AO.Rooted

/-! Edge contraction on explicit graphical flags. The extra edge remains
in every lifted nonempty flat. All the other edge labels are preserved,
including labels made parallel by contraction. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation Relation
namespace AO.Flats

variable {V E D : Type} {H : Graph V E} {K : Graph V D}

structure Contraction (H : Graph V E) (K : Graph V D) where
  e : E
  j : D ↪ E
  miss : ∀ a, j a ≠ e
  cover : ∀ b, b = e ∨ ∃ a, j a = b
  ht : ∀ a, K.tail a = merge (H.tail e) (H.head e) (H.tail (j a))
  hh : ∀ a, K.head a = merge (H.tail e) (H.head e) (H.head (j a))

def coneContract (G : Graph V E) (u v : V) :
    Contraction (cone (insertEdge G u v)) (contract (cone G) (some u) (some v)) where
  e := Sum.inl none
  j := ⟨Sum.map some id,by
    rintro (a|a) (b|b) h <;> simp_all⟩
  miss := by rintro (a|a) <;> simp
  cover := by
    rintro ((_ | a) | a)
    · exact .inl rfl
    · exact .inr ⟨Sum.inl a,rfl⟩
    · exact .inr ⟨Sum.inr a,rfl⟩
  ht := by rintro (a|a) <;> rfl
  hh := by rintro (a|a) <;> rfl

namespace Contraction
variable (c : Contraction H K)

def up (S : Finset D) := insert c.e (S.map c.j)
def down (T : Finset E) [Fintype D] := univ.filter fun a => c.j a ∈ T

lemma mem_up (S : Finset D) (a : D) : c.j a ∈ c.up S ↔ a ∈ S := by
  simp [up,c.miss]

lemma self_up (S : Finset D) : c.e ∈ c.up S := mem_insert_self _ _

lemma down_up [Fintype D] (S : Finset D) : c.down (c.up S) = S := by
  ext a
  simp [down,mem_up]

lemma up_down [Fintype D] {T : Finset E} (ht : c.e ∈ T) : c.up (c.down T) = T := by
  ext b
  rcases c.cover b with rfl|⟨a,rfl⟩
  · exact iff_of_true (c.self_up _) ht
  · simp [mem_up,down]

lemma up_univ [Fintype D] [Fintype E] : c.up univ = univ := by
  ext b
  rcases c.cover b with rfl|⟨a,rfl⟩
  · exact iff_of_true (c.self_up _) (mem_univ _)
  · simp [mem_up]

lemma up_insert (S : Finset D) (a : D) :
    c.up (insert a S) = insert (c.j a) (c.up S) := by
  rw [up,map_insert,up,insert_comm]

lemma up_card (S : Finset D) : (c.up S).card = S.card + 1 := by
  have h : c.e ∉ S.map c.j := by
    rw [mem_map]
    rintro ⟨a,_,he⟩
    exact c.miss a he
  rw [up,card_insert_of_not_mem h,card_map]

def fold := merge (H.tail c.e) (H.head c.e)
lemma mt (a) : c.fold (H.tail (c.j a)) = K.tail a := (c.ht a).symm
lemma mh (a) : c.fold (H.head (c.j a)) = K.head a := (c.hh a).symm
lemma self_fold : c.fold (H.tail c.e) = c.fold (H.head c.e) := by
  by_cases h : H.head c.e = H.tail c.e <;> simp [fold,merge,h]

lemma walk_down {S : Finset D} {x y : V}
    (h : ReflTransGen (Link H (c.up S)) x y) :
    ReflTransGen (Link K S) (c.fold x) (c.fold y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    apply ih.trans
    obtain ⟨b,hb,hh⟩ := h
    rcases c.cover b with rfl|⟨a,rfl⟩
    · rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [self_fold]
    · have ha := (c.mem_up _ _).mp hb
      rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [c.mt,c.mh]
      · exact .single ⟨a,ha,.inl ⟨rfl,rfl⟩⟩
      · exact .single ⟨a,ha,.inr ⟨rfl,rfl⟩⟩

lemma walk_fold (S : Finset D) (x : V) :
    ReflTransGen (Link H (c.up S)) x (c.fold x) := by
  by_cases h : x = H.tail c.e
  · subst x
    simp only [fold,merge,if_true]
    exact .single ⟨_,c.self_up S,.inl ⟨rfl,rfl⟩⟩
  · simp only [fold,merge,if_neg h]
    exact .refl

lemma symm_link (T : Finset E) : Symmetric (Link H T) := by
  rintro x y ⟨b,hb,h⟩
  exact ⟨b,hb,h.symm⟩

lemma walk_up {S : Finset D} {x y : V}
    (h : ReflTransGen (Link K S) x y) :
    ReflTransGen (Link H (c.up S)) x y := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    apply ih.trans
    obtain ⟨a,ha,hh⟩ := h
    have hstep : ReflTransGen (Link H (c.up S)) (K.tail a) (K.head a) := by
      rw [← c.mt, ← c.mh]
      have := ReflTransGen.symmetric (symm_link _) (c.walk_fold S (H.tail (c.j a)))
      exact (this.tail ⟨_,(c.mem_up _ _).mpr ha,.inl ⟨rfl,rfl⟩⟩).trans (c.walk_fold _ _)
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hstep
    · exact ReflTransGen.symmetric (symm_link _) hstep

variable [Fintype D] [Fintype E]
theorem up_close (S : Finset D) : c.up (close K S) = close H (c.up S) := by
  ext b
  rcases c.cover b with rfl|⟨a,rfl⟩
  · exact iff_of_true (c.self_up _) (subset_close H _ (c.self_up _))
  rw [mem_up,mem_close,mem_close]
  constructor
  · intro h
    have hh := c.walk_up h
    rw [← c.mt, ← c.mh] at hh
    exact ((c.walk_fold S _).trans hh).trans
      (ReflTransGen.symmetric (symm_link _) (c.walk_fold S _))
  · intro h
    simpa only [c.mt,c.mh] using c.walk_down h

end Contraction
end AO.Flats
