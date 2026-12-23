import KeepTail

/-!
# A sharp bound when the number of possible replacements is bounded
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def localLimit (H : Graph V) (W : Finset V) (q : V → ℝ) (n : ℕ) (t : ℝ) :=
  ∀ Y ⊆ W, Legal H Y → ∀ u ∈ Y, (available H W Y u).card ≤ n ∧
    charge q (available H W Y u) ≤ t

theorem finite_exchange (hz : ∀ v, 0 ≤ z v) (hq : ∀ v, 0 ≤ q v) (hw : ∀ v, 0 ≤ w v)
    (hl : localLimit H W q n t) (ht : 0 < t) (hn : 2 ≤ n) :
    fanSum H W z q w ≤ finiteRatio n t * layer H W z q w 2 := by
  rw [by_pivot,layer_by_pivot]
  unfold sumOn volume
  rw [mul_sum]
  refine sum_le_sum fun Y hy => ?_
  dsimp only
  by_cases hY : Legal H Y
  · simp only [okay,hY,↓reduceIte,one_mul]
    conv_rhs => rw [mul_left_comm (finiteRatio ..),mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (Rounding.product_nn hz Y)
    obtain ⟨hc,hs⟩ := hl Y (mem_powerset.mp hy) hY u hu
    have h : closedUnder (allows H Y u) := fun _ _ h₀ h₁ => allows_sub h₀ h₁
    rw [mul_left_comm (finiteRatio ..)]
    refine mul_le_mul_of_nonneg_left ?_ (hw u)
    simpa only [sumAt,tail,faceMass,faces,sum_filter,mul_ite,mul_one,mul_zero] using
      tail_bound h hq hc hs ht hn
  simp [okay,hY]

theorem local_upper (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v)
    (hl : localLimit H W (fun v => z v * p v) n t) (ht : 0 < t) (hn : 2 ≤ n) :
    gap H W z p w ≤ finiteRatio n t * cubic H W z p w := by
  rw [leading]
  exact (sandwich hb hz hp hw (fun _ => le_rfl) (free_scale hp H)).2.trans
    (finite_exchange hz (fun v => mul_nonneg (hz v) (hp v).1)
      (fun v => mul_nonneg (hw v) (hp v).1) hl ht hn)

end
end Flagship.Containers.Routing.Persistence
