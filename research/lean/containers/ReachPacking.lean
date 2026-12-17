import ReachConditional

/-!
# Suppressed witnesses have bounded mass after controlling local overlaps
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

open Universality.Pivot
namespace Reach



theorem level_load (ht : 0 ≤ t) (ha : ∀ F ∈ A, F.card = k)
    (hc : ∀ F ∈ A, Z H W t (X ∪ F) ≤ x * Z H W t X) :
    loadSum A H W t X ≤ (A.card * chance t^k * x) * Z H W t X := by
  unfold loadSum
  have h := sum_le_sum (s:=A) (fun F hf =>
    mul_le_mul_of_nonneg_left (hc F hf) (pow_nonneg (chance_nn ht) k))
  refine le_trans (le_of_eq (sum_congr rfl fun F hf => by rw [ha F hf])) (h.trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem packing (ht : 0 ≤ t) (hx : Legal H X) (hw : 1 ≤ w)
    (ha : ∀ F ∈ A, F ⊆ W ∧ F.card = k)
    (hc : ∀ F ∈ A, Z H W t (X ∪ F) ≤ 1/8 * Z H W t X)
    (hh : ∀ F ∈ A, ∀ B ⊆ A, boost id B F (chance t) ≤ w) :
    A.card * chance t^k ≤ 16*w*D H W t X := by
  let b := 1/(2*w)
  have hw₀ : 0 < w := by linarith
  have hb : 0 < b := by unfold b;positivity
  have hb' : b ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hl := damp_lower ht hb.le (fun F hf => (ha F hf).1)
    (level_load ht (fun F hf => (ha F hf).2) hc)
  have hu := damp_moment (chance_nn ht) (chance_top _).le hb.le hb' ha
    (fun F hf B hB => by
      refine (mul_le_mul_of_nonneg_left (hh F hf B hB) hb.le).trans_eq ?_
      unfold b
      field_simp)
  rw [coin_intensity] at hu
  have hf := hl.trans hu
  have hz : Real.exp (-D H W t X) = Z H W t X := by
    rw [D,neg_neg,Real.exp_log (Z_pos ht hx W)]
  rw [←hz,←Real.exp_add,Real.exp_le_exp] at hf
  have he : b*(A.card*chance t^k) ≤ 8*D H W t X := by linarith
  unfold b at he
  rw [div_mul_eq_mul_div] at he
  exact le_trans (by rw [one_mul]) (show 1*(A.card*chance t^k) ≤ 16*w*D H W t X by
    linarith [(div_le_iff₀ (by positivity)).mp he])

end Reach
end Sprinkle

end
end Flagship.Containers.Routing
