import RectRows

/-!
# Extracting a bounded-degree subgraph or a sparse rectangle

For caps B on the left and C on the right the two capacity totals
are allowed to differ by a factor of two.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {S T L R : Type} {f : S → T} {P : Finset S} {G E : Matrix L R} {B C : ℕ}

def sat [Fintype T] (f : S → T) (B : ℕ) (P : Finset S) :=
  univ.filter fun a => B ≤ (fibre f P a).card

theorem sat_size [Fintype T] (f : S → T) (B : ℕ) (P : Finset S) :
    (sat f B P).card * B ≤ P.card := by
  have ht : Set.MapsTo f (↑P) (↑(univ : Finset T)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise ht]
  calc
    _ = ∑ _a ∈ sat f B P, B := by simp
    _ ≤ ∑ a ∈ sat f B P, (fibre f P a).card := by
      exact sum_le_sum fun _ ha => (mem_filter.mp ha).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem maximal [Fintype L] [Fintype R] (E : Matrix L R) (B C : ℕ) :
    ∃ G ⊆ E, limited Prod.fst B G ∧ limited Prod.snd C G ∧
      remain E (sat Prod.fst B G) (sat Prod.snd C G) ⊆ G := by
  let _ : DecidableEq (L × R) := Classical.typeDecidableEq _
  let T := E.powerset.filter fun G => limited Prod.fst B G ∧ limited Prod.snd C G
  have ht : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [limited,fibre]⟩⟩
  obtain ⟨G,hg,hm⟩ := exists_max_image T Finset.card ht
  obtain ⟨he,hl,hr⟩ := mem_filter.mp hg
  refine ⟨G,mem_powerset.mp he,hl,hr,?_⟩
  intro e he'
  obtain ⟨hee,ha,hb⟩ := mem_remain.mp he'
  simp only [sat,mem_filter,mem_univ,true_and,not_le] at ha hb
  have hi : insert e G ∈ T := mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hee (mem_powerset.mp he)),hl.add ha,hr.add hb⟩
  by_contra h
  have h₁ := hm _ hi
  rw [card_insert_of_notMem h] at h₁
  omega

def size (T : Type) [Fintype T] := (Fintype.card T:ℝ)
def thin [Fintype T] (ρ : ℝ) (U : Finset T) : Prop := (U.card:ℝ) ≤ ρ * size T

theorem size_pos (T : Type) [Fintype T] [Nonempty T] : 0 < size T :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem size_nn (T : Type) [Fintype T] : 0 ≤ size T :=
  Nat.cast_nonneg _

theorem sat_thin [Fintype T] {r : ℝ} (hb : 0 < B) (h : (P.card:ℝ) ≤ r*(size T*B))
    (f : S → T) : thin r (sat f B P) := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr hb)
  rw [mul_assoc r]
  exact le_trans (by exact_mod_cast sat_size f B P) h

variable [Fintype L] [Fintype R] {J ρ : ℝ}

def Sparse (E : Matrix L R) (ρ J : ℝ) : Prop :=
  ∃ U V, thin (4*ρ) U ∧ thin (4*ρ) V ∧ ((remain E U V).card:ℝ) < J

structure Caps (L R : Type) [Fintype L] [Fintype R] (B C : ℕ) (J : ℝ) : Prop where
  pos : 0 < B
  pos' : 0 < C
  left : size L*B = J
  right : J ≤ size R*C
  upper : size R*C ≤ 2*J

theorem extract (hc : Caps L R B C J) (hj : 0 ≤ J)
    (hr : 0 < ρ) (hr' : 4*ρ ≤ 1) (he : ¬ Sparse E ρ J) :
    ∃ G ⊆ E, limited Prod.fst B G ∧ limited Prod.snd C G ∧ 4*ρ*J ≤ G.card := by
  obtain ⟨G,hg,hl,hg',hs⟩ := maximal E B C
  refine ⟨G,hg,hl,hg',?_⟩
  by_contra! ht
  apply he
  refine ⟨_,_,?_,?_,(Nat.cast_le.mpr (card_le_card hs)).trans_lt
    (ht.trans_le (mul_le_of_le_one_left hj hr'))⟩
  · exact sat_thin hc.pos (by rw [hc.left]; exact ht.le) _
  exact sat_thin hc.pos' (ht.le.trans (mul_le_mul_of_nonneg_left hc.right (by positivity))) _

end
end Robust
