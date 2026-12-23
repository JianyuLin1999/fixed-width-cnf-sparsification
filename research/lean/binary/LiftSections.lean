import LiftChoices
import LetterRestore

/-!
# Simultaneous control of block and witness marginals
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

def Pinned (g : (Fin m → Fin M) → Assignment b) (A : Finset (Fin b))
    (Z : Finset (Fin m → Fin M)) : Prop :=
  ∀ w ∈ Z, ∀ z ∈ Z, ∀ j ∉ A, g w j = g z j

def Loose (g : (Fin m → Fin M) → Assignment b) (A : Finset (Fin b))
    (W : Finset (Fin m → Fin M)) (D : ℝ) : Prop :=
  ∀ H ⊆ A, ∀ Z ⊆ W, (∀ w ∈ Z, ∀ z ∈ Z, ∀ j ∈ H, g w j = g z j) →
    (Z.card:ℝ)*D^H.card ≤ W.card

theorem loose_le {H : Finset (Fin b)} (hp : 0 < M) (hb : 1 ≤ B) (hd : 1 ≤ D)
    (hj : H ⊆ A)
    (hs : score L B I Z / D^(A \ H).card ≤ score L B I W / D^A.card) :
    (Z.card:ℝ)*D^H.card ≤ W.card := by
  have hbp := zero_lt_one.trans_le hb
  have hdp := zero_lt_one.trans_le hd
  rw [← card_sdiff_add_card_eq_card hj,pow_add,score,score] at hs
  field_simp at hs
  exact hs

/-- The two flatness statements are separate. Nothing about conditional
independence of letters and witnesses is required. -/
theorem restore (g : (Fin m → Fin M) → Assignment b)
    (hp : 0 < M) (hb : 1 ≤ B) (hd : 1 ≤ D)
    (hm : (M:ℝ)^m * D^b < W.card * B^L.card) :
    ∃ I A Z, Z ⊆ W ∧ Z.Nonempty ∧ Frozen I Z ∧ Pinned g A Z ∧ (L ∩ I).Nonempty ∧
      Flat I Z (B/M) ∧ Loose g A Z D := by
  let E := (univ ×ˢ univ ×ˢ W.powerset).filter
    fun u : Finset (Fin m) × Finset (Fin b) × Finset (Fin m → Fin M) =>
      Frozen u.1 u.2.2 ∧ Pinned g u.2.1 u.2.2
  have ha : (univ,univ,W) ∈ E := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,
      mem_product.mpr ⟨mem_univ _,mem_powerset_self _⟩⟩,?_,?_⟩ <;> simp [Frozen,Pinned]
  obtain ⟨⟨I,A,Z⟩,hi,hmax⟩ := exists_max_image E
    (fun u => score L B u.1 u.2.2 / D^u.2.1.card) ⟨_,ha⟩
  have hdp : 0 < D := zero_lt_one.trans_le hd
  have h₁ : 1 < score L B I Z := by
    refine lt_of_lt_of_le ?_ ((hmax _ ha).trans ?_)
    · change 1 < score L B univ W / D^(univ : Finset (Fin b)).card
      rw [score,inter_univ,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
        lt_div_iff₀ (by positivity),one_mul,lt_div_iff₀ (by positivity),mul_comm (D^b)]
      exact hm
    · change score L B I Z / D^A.card ≤ score L B I Z
      exact div_le_self (by have := zero_lt_one.trans_le hb; unfold score; positivity)
        (one_le_pow₀ hd)
  have hz : Z ⊆ W :=
    mem_powerset.mp (mem_product.mp (mem_product.mp (mem_filter.mp hi).1).2).2
  have hf : Frozen I Z := (mem_filter.mp hi).2.1
  have hg : Pinned g A Z := (mem_filter.mp hi).2.2
  refine ⟨I,A,Z,hz,?_,hf,hg,?_,?_,?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    norm_num [score,h] at h₁
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [score,h,card_empty,pow_zero,mul_one,lt_div_iff₀ (by positivity),one_mul] at h₁
    exact (not_lt_of_ge hf.le) (by exact_mod_cast h₁)
  · intro J hj R hr hh
    apply score_le (L := L) hp hb hj
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < D^A.card)).mp
    refine hmax (I \ J,A,R) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,
      mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (hr.trans hz)⟩⟩,?_,
      fun _ hw _ hv => hg _ (hr hw) _ (hr hv)⟩)
    intro w hw v hv j h₀
    by_cases hu : j ∈ J
    · exact hh _ hw _ hv _ hu
    exact hf _ (hr hw) _ (hr hv) _ (fun h => h₀ (mem_sdiff.mpr ⟨h,hu⟩))
  intro H hj R hr hh
  apply loose_le (I := I) (L := L) hp hb hd hj
  refine hmax (I,A \ H,R) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,
    mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (hr.trans hz)⟩⟩,
    fun _ hw _ hv => hf _ (hr hw) _ (hr hv),?_⟩)
  intro w hw v hv j h₀
  by_cases hu : j ∈ H
  · exact hh _ hw _ hv _ hu
  exact hg _ (hr hw) _ (hr hv) _ (fun h => h₀ (mem_sdiff.mpr ⟨h,hu⟩))

end
end Flagship.Binary.Lift
