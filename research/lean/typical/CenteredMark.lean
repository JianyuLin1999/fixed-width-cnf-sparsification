import PinnedClique
import MarkedSample

/-!
# The centered sum for one mark on a common neighborhood
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}


def center (H : Graph n 2) (F : Finset (Point n)) (X Y : Point n) :=
  ∑ v ∈ nexts H X, mark H F Y v

theorem freq_le (hn : 0 < n) (F : Finset (Point n)) (hy : Y.card ≤ t) :
    freq H F Y ≤ 2^t := by
  have hh : (↑(row F Y ∩ nexts H Y).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (row F Y ∩ nexts H Y)).trans_eq (Fintype.card_fin n)
  rw [freq,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm _ (n:ℝ)]
  exact mul_le_mul hh (pow_le_pow_right₀ (by norm_num) hy) (by positivity) (by positivity)

theorem mark_le (hn : 0 < n) (F : Finset (Point n)) (hy : Y.card ≤ t) (v : Fin n) :
    |mark H F Y v| ≤ 2^t := by
  unfold mark
  have h : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  exact abs_le.mpr (by constructor <;> linarith [freq_le (H:=H) hn F hy,flag_nn (v ∈ row F Y),flag_le (v ∈ row F Y),freq_nn H F Y])

theorem center_abs (hn : 0 < n) (hc : Common (t+t) x H)
    (hx : x ≤ 1) (hi : i ≤ t) (hs : X.card = i) (hy : Y ⊆ X) :
    |center H F X Y| ≤ 2*2^t*(Links.ratio i*n) := by
  have hh := (hc X (by omega)).2
  rw [hs] at hh
  have hv := mul_le_mul_of_nonneg_right hx
    (mul_nonneg (ratio_pos i).le (Nat.cast_nonneg n))
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=nexts H X)
    (fun v _ => mark_le (H:=H) hn F ((card_le_card hy).trans (hs.le.trans hi)) v)).trans
  rw [sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right (show ((nexts H X).card:ℝ) ≤ 2*(Links.ratio i*n)
    by linarith) (by positivity : (0:ℝ) ≤ 2^t)]

theorem center_formula (H : Graph n 2) (F : Finset (Point n)) (X Y : Point n) :
    center H F X Y = (↑(row F Y ∩ nexts H X).card:ℝ) -
      (↑(nexts H X).card:ℝ)*freq H F Y := by
  unfold center mark
  rw [sum_sub_distrib,flag_sum,sum_const,nsmul_eq_mul]
  congr 3
  ext v
  simp [and_comm]

theorem center_mean (hn : 0 < n) (H : Graph n 2) (F : Finset (Point n)) (hy : Y.card ≤ i) :
    Links.ratio (i-Y.card) * (↑(row F Y ∩ nexts H Y).card:ℝ) =
      Links.ratio i*n*freq H F Y := by
  rw [freq,Links.ratio,Links.ratio,pow_sub₀ _ (by norm_num) hy]
  field_simp

theorem center_typical (hn : 0 < n) (hc : Common (t+t) x H)
    (hx : x ≤ e) (he : 0 ≤ e) (hi : i ≤ t) (hs : X.card = i) (hy : Y ⊆ X)
    (hg : |(↑(row F Y ∩ nexts H X).card:ℝ) -
        Links.ratio (i-Y.card)*(↑(row F Y ∩ nexts H Y).card:ℝ)| ≤
      2*e*Links.ratio (i-Y.card)*n) :
    |center H F X Y| ≤ 3*e*2^t*(Links.ratio i*n) := by
  have hyi : Y.card ≤ i := (card_le_card hy).trans_eq hs
  have hyo := hyi.trans hi
  have hp := mul_nonneg (ratio_pos i).le (Nat.cast_nonneg n)
  have hh := hc X (by omega)
  rw [hs] at hh
  have hb : |Links.ratio i*n - (↑(nexts H X).card:ℝ)| ≤ e*(Links.ratio i*n) := by
    exact abs_le.mpr (by constructor <;> linarith [hh.1,hh.2,mul_le_mul_of_nonneg_right hx hp])
  have hQ : Links.ratio (i-Y.card) ≤ 2^t*Links.ratio i := by
    rw [Links.ratio,Links.ratio,pow_sub₀ _ (by norm_num) hyi]
    field_simp
    exact pow_le_pow_right₀ (by norm_num) hyo
  rw [center_formula]
  rw [center_mean hn H F hyi] at hg
  have ha := abs_sub_le (↑(row F Y ∩ nexts H X).card:ℝ)
    (Links.ratio i*n*freq H F Y) ((↑(nexts H X).card:ℝ)*freq H F Y)
  apply ha.trans
  rw [← sub_mul,abs_mul,abs_of_nonneg (freq_nn _ _ _)]
  have h₂ := mul_le_mul hb (freq_le hn F hyo (H:=H)) (freq_nn _ _ _) (mul_nonneg he hp)
  linarith [mul_le_mul_of_nonneg_right hQ (show 0 ≤ e*n by positivity)]

end
end Typical.Survival
