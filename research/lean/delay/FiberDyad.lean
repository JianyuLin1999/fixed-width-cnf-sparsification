import FiberPrices

/-!
# A dyadic decomposition of the ninety-sixth power
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem high_power (hx : 7/10 ≤ x) (hu : x ≤ 1) :
    x^96 ≤ 1-(13/4)*(1-x) := by
  have h : 0 ≤ x := by linarith
  apply (pow_le_pow_of_le_one h hu (show 16 ≤ 96 by decide)).trans
  have he : 13/4 ≤ (1+x)*(1+x^2)*(1+x^4)*(1+x^8) := by
    have h₀ : (0:ℝ) ≤ 7/10 := by norm_num
    calc
      _ ≤ (1+(7/10:ℝ))*(1+(7/10:ℝ)^2)*(1+(7/10:ℝ)^4)*(1+(7/10:ℝ)^8) := by norm_num
      _ ≤ _ := by gcongr
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)]

theorem low_power (hx : 0 ≤ x) (hu : x ≤ 7/10) (hh : x/12 ≤ η) : x^96 ≤ η^12 := by
  have he : x^7 ≤ 1/12 :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ x) hu 7).trans (by norm_num)
  have hh' : x^8 ≤ η := by
    linarith only [hh,mul_le_mul_of_nonneg_left he hx]
  rw [show (96:ℕ) = 8*12 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hh' _

theorem next_mesh (k : ℕ) : mesh (k+1) = mesh k/2 := by
  rw [mesh,mesh,pow_succ]
  ring

theorem band_exists (hx : 0 < x) (hu : x ≤ 7/10) :
    ∃ j, 6*mesh (j+4) ≤ x ∧ x/12 ≤ mesh (j+4) := by
  let P : ℕ → Prop := fun j => 6*mesh (j+4) ≤ x
  have hh : ∃ j, P j := by
    obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < x/6 by positivity)
      (show (1/2:ℝ) < 1 by norm_num)
    have hs : mesh (j+4) ≤ mesh j := mesh_anti (by omega)
    change mesh j < x/6 at hj
    exact ⟨j,by unfold P; linarith⟩
  refine ⟨Nat.find hh,Nat.find_spec hh,?_⟩
  match he : Nat.find hh with
  | 0 =>
    norm_num [mesh]
    linarith
  | j+1 =>
    have hj : ¬ P j := Nat.find_min hh (by omega)
    unfold P at hj
    rw [show j+1+4 = j+4+1 by omega,next_mesh]
    linarith

def gain (x : ℝ) (j : ℕ) := if 6*mesh (j+4) ≤ x then 3*mesh (j+4)^12 else 0

theorem gain_nn (x : ℝ) (j : ℕ) : 0 ≤ gain x j := by
  unfold gain
  split
  · have := mesh_pos (j+4)
    positivity
  exact le_rfl

theorem enough (hx : 0 ≤ x) (hu : x ≤ 7/10) :
    ∃ n : ℕ, ∀ m ≥ n, x^96 ≤ ∑ j ∈ range m, gain x j := by
  rcases hx.eq_or_lt with h|h
  · refine ⟨0,fun m _ => ?_⟩
    rw [←h,zero_pow (by decide : (96:ℕ) ≠ 0)]
    exact sum_nonneg fun j _ => gain_nn _ j
  obtain ⟨j,hj,hh⟩ := band_exists h hu
  refine ⟨j+1,fun m hm => ?_⟩
  apply le_trans _ (single_le_sum (f:=gain x) (fun i _ => gain_nn _ i)
    (mem_range.mpr (show j < m by omega)))
  rw [gain,if_pos hj]
  linarith only [low_power hx hu hh,show 0 ≤ mesh (j+4)^12 by positivity]

end
end Flagship.Containers.Routing.Fibers
