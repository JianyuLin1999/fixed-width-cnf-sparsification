import Overlap
import Trials

/-!
# Finite extension moments, including forced old edges
-/
namespace Typical.Moments
open Finset Extensions Blocks Trials
open scoped Classical
noncomputable section
variable {n k i t b l : ℕ} {X R U : Point n} {F : Graph n k} {W δ : ℝ}

def space (n k : ℕ) := (2:ℝ)^Fintype.card (Edge n k)
theorem space_pos (n k : ℕ) : 0 < space n k := by unfold space; positivity

theorem count_hosts (F : Graph n k) :
    ((hosts F).card:ℝ) = space n k * fee F := by
  rw [cast_card_hosts,space,fee,← div_eq_mul_one_div]

theorem as_choices (H : Graph n k) (X : Point n) (t : ℕ) :
    grows H X t = (choices X t).filter fun U => fresh k X U ⊆ H := by
  ext U
  simp [and_assoc]

theorem extend_hosts (F : Graph n k) (X U : Point n) :
    ((hosts F).filter fun H => fresh k X U ⊆ H) = hosts (F ∪ fresh k X U) := by
  ext H
  simp [union_subset_iff]

theorem expose_one (F : Graph n k) (X : Point n) (t : ℕ) (f : Graph n k → ℝ) :
    ∑ H ∈ hosts F, ((grows H X t).card:ℝ)*f H =
      ∑ U ∈ choices X t, ∑ H ∈ hosts (F ∪ fresh k X U), f H := by
  have hx (H : Graph n k) : ((grows H X t).card:ℝ)*f H =
      ∑ U ∈ choices X t, if fresh k X U ⊆ H then f H else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← as_choices]
  simp_rw [hx]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [← sum_filter,extend_hosts]

/-- A recursive proof of the moment expansion. R need only contain the
new vertices of every extension already exposed. -/
theorem forced_moment (hs : Sparse n k X.card t b W δ)
    (hF : F ⊆ edges n k (X ∪ R)) (hR : R.card + l*t ≤ b*t) :
    ∑ H ∈ hosts F, ((grows H X t).card:ℝ)^l ≤
      space n k * fee F * ((1+δ)*ideal n k X.card t)^l := by
  induction l generalizing F R with
  | zero => simp [count_hosts]
  | succ l ih =>
    simp_rw [pow_succ' _ l]
    rw [expose_one]
    have he (U) (hu : U ∈ choices X t) :
        ∑ H ∈ hosts (F ∪ fresh k X U), ((grows H X t).card:ℝ)^l ≤
          space n k * fee (F ∪ fresh k X U) * ((1+δ)*ideal n k X.card t)^l := by
      have ht := (mem_choices.mp hu).1
      have hc := card_union_le R U
      rw [Nat.succ_mul] at hR
      refine ih (R:=R ∪ U) ?_ (by omega)
      rw [← union_assoc]
      exact union_subset (hF.trans (Induced.edges_mono subset_union_left))
        (sdiff_subset.trans (Induced.edges_mono (union_subset_union subset_union_left Subset.rfl)))
    apply (sum_le_sum he).trans
    rw [← sum_mul,← mul_sum]
    have hh := sum_overlapping hs hF (by omega)
    have hi := ideal_pos hs.size k X.card t
    have hd := hs.err
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (space_pos n k).le)
      (show 0 ≤ ((1+δ)*ideal n k X.card t)^l by positivity)).trans_eq (by ring)

theorem growth_moment (hs : Sparse n k X.card t b W δ) :
    ∑ H ∈ hosts (edges n k X), ((grows H X t).card:ℝ)^b ≤
      space n k * fee (edges n k X) * ((1+δ)*ideal n k X.card t)^b :=
  forced_moment hs (R:=∅) (by simp) (by simp)

theorem layer_sum (i : ℕ) (f : Graph n k → Point n → ℝ) :
    ∑ H, ∑ X ∈ layer i H, f H X =
    ∑ X ∈ sets n i, ∑ H ∈ hosts (edges n k X), f H X := by
  have he (H : Graph n k) :
      layer i H = (sets n i).filter fun X => edges n k X ⊆ H := by
    ext X
    simp [layer,solutions,and_comm]
  simp_rw [he,hosts,sum_filter]
  rw [sum_comm]

def expected (n k j : ℕ) := (n.choose j:ℝ) / (2:ℝ)^(j.choose k)

theorem layer_sum_const (n k i : ℕ) (z : ℝ) :
    ∑ X ∈ sets n i, space n k * fee (edges n k X) * z =
      space n k * expected n k i * z := by
  have hh (X) (hx : X ∈ sets n i) : fee (edges n k X) = 1/(2:ℝ)^(i.choose k) := by
    rw [fee,edges_card,mem_sets.mp hx]
  rw [sum_congr rfl (show ∀ X ∈ sets n i, space n k * fee (edges n k X) * z =
    space n k * (1/(2:ℝ)^(i.choose k)) * z from fun X hx => by rw [hh X hx]),
    sum_const,card_sets,nsmul_eq_mul]
  unfold expected
  ring

theorem first_moment (n k j : ℕ) :
    ∑ H : Graph n k, ((layer j H).card:ℝ) = space n k * expected n k j := by
  have hh := layer_sum (n:=n) (k:=k) j (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,count_hosts] at hh
  rw [hh]
  simpa only [mul_one] using layer_sum_const n k j 1

theorem expected_le (hk : 0 < k) (n t : ℕ) :
    expected n k t ≤ ideal n k 0 t := by
  rw [ideal,volume_root hk,div_right_comm]
  exact div_le_div_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)

def powerSum (H : Graph n k) (i t b : ℕ) :=
  ∑ X ∈ layer i H, ((grows H X t).card:ℝ)^b

theorem power_sum_moment (hk : 0 < k) (hs : Sparse n k i t b W δ) :
    ∑ H : Graph n k, powerSum H i t b ≤
    space n k * ideal n k 0 i * ((1+δ)*ideal n k i t)^b := by
  unfold powerSum
  rw [layer_sum]
  have hh (X) (hx : X ∈ sets n i) :
      ∑ H ∈ hosts (edges n k X), ((grows H X t).card:ℝ)^b ≤
        space n k * fee (edges n k X) * ((1+δ)*ideal n k i t)^b := by
    rw [← mem_sets.mp hx] at hs ⊢
    exact growth_moment hs
  apply (sum_le_sum hh).trans
  rw [layer_sum_const]
  have hd := hs.err
  have hi := ideal_pos hs.size k i t
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (expected_le hk n i) (space_pos _ _).le) (by positivity)

theorem unforced (hk : 0 < k) (hs : Sparse n k 0 t b W δ) :
    ∑ H : Graph n k, ((layer t H).card:ℝ)^b ≤ space n k * ((1+δ)*ideal n k 0 t)^b := by
  have hh := forced_moment (X:=∅) (F:=∅) (R:=∅) (l:=b) (by simpa using hs : Sparse n k
    (∅:Point n).card t b W δ) (by simp) (by simp)
  simpa [hosts,grows_empty hk,fee] using hh

end
end Typical.Moments
