import BinaryLaw

/-!
# Density and peak certificates from the same collection of intact blocks
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


theorem outside {i : Fin m} (hi : i ∉ deficient Y G δ) :
    (1-δ)*(h:ℝ)^2 ≤ load Y G i :=
  le_of_not_gt (fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))

theorem retained_size (hl : ((deficient Y G δ).card:ℝ) < x*m) (hh : 0 < h) (hd : δ < 1) :
    ((m*h:ℕ):ℝ) * ((1-x)*(1-δ)*h/2) < ((G ∩ input m Y).card:ℝ) := by
  let S := univ \ deficient Y G δ
  have hc : (S.card:ℝ) + ((deficient Y G δ).card:ℝ) = m := by
    have he := card_sdiff_add_card_eq_card (subset_univ (deficient Y G δ))
    rw [card_univ,Fintype.card_fin] at he
    exact_mod_cast he
  have hm : (1-x)*m < S.card := by linarith
  have h2 : (1-x)*m * ((1-δ)*(h:ℝ)^2) < 2*((G ∩ input m Y).card:ℝ) := by
    calc
      _ < S.card * ((1-δ)*(h:ℝ)^2) :=
        mul_lt_mul_of_pos_right hm (mul_pos (sub_pos.mpr hd) (by positivity))
      _ = ∑ _i ∈ S, ((1-δ)*(h:ℝ)^2) := by simp
      _ ≤ ∑ i ∈ S, (load Y G i:ℝ) :=
        sum_le_sum (fun _ hi => outside (mem_sdiff.mp hi).2)
      _ ≤ _ := by exact_mod_cast (sum_le_sum_of_subset (f := load Y G) (subset_univ S)).trans_eq
                    (total_load Y G)
  push_cast
  linarith only [h2]

theorem retained_peak (hl : ((deficient Y G δ).card:ℝ) < x*m) (hh : 0 < h) (hx : x ≤ 1) :
    ∃ v, (1-δ)*h ≤ (degree (G ∩ input m Y) (v,true):ℝ) := by
  have h1 := hl.trans_le (show x*m ≤ (m:ℝ) by nlinarith)
  have h2 : (deficient Y G δ).card < (univ : Finset (Fin m)).card := by
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast h1
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h2
  by_contra! hneg
  have h3 : (load Y G i:ℝ) < (1-δ)*(h:ℝ)^2 := by
    let : NeZero h := ⟨hh.ne'⟩
    unfold load
    push_cast
    apply lt_of_lt_of_eq (b := ∑ _v : Fin h, (1-δ)*(h:ℝ))
    · exact sum_lt_sum_of_nonempty univ_nonempty fun v _ => hneg (finProdFinEquiv (i,v))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  exact h3.not_ge (outside hi)

def Witness (F G : CNF n) (D R : ℝ) :=
  n * D < ((G ∩ F).card:ℝ) ∧ ∃ v, R < (degree (G ∩ F) (v,true):ℝ)

theorem Witness.mono {F G G' : CNF n} (hw : Witness F G D R)
    (hs : G ∩ F ⊆ G' ∩ F) : Witness F G' D R := by
  obtain ⟨hd,v,hv⟩ := hw
  exact ⟨hd.trans_le (Nat.cast_le.mpr (card_le_card hs)),v,
    hv.trans_le (Nat.cast_le.mpr (degree_mono hs _))⟩

theorem certify (hl : ((deficient Y G δ).card:ℝ) < x*m) (hh : 0 < h) (hd : δ < 1)
    (hx : x ≤ 1) (hD : D ≤ (1-x)*(1-δ)*h/2) (hR : R < (1-δ)*h) :
    Witness (input m Y) G D R := by
  obtain ⟨v,hv⟩ := retained_peak hl hh hx
  exact ⟨(mul_le_mul_of_nonneg_left hD (by positivity)).trans_lt (retained_size hl hh hd),v,
    hR.trans_le hv⟩

end
end Flagship.Binary
