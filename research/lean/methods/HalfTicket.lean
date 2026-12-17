import HalfAsymptotic
import HalfTransfer

/-!
# The amount of slack allowed by the proposed dyadic price
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

theorem ticket_root (hm : 0 < m) (hK : 0 < K)
    (hu : 128*K ≤ m*(1+√(1/128))) :
    ∃ x, 0 < x ∧ 128*K*x ≤ 1 ∧ ticket K x = 1/m := by
  let b := 1/(128*K)
  have hb : 0 < b := by unfold b;positivity
  have hc : Continuous (ticket K) := by unfold ticket;fun_prop
  have h₁ : ticket K b = (1+√(1/128))/(128*K) := by
    rw [ticket,show K*b = 1/128 by unfold b;field_simp]
    unfold b
    ring
  have h₂ : 1/(m:ℝ) ∈ Set.Icc (ticket K 0) (ticket K b) := by
    constructor
    · simp only [ticket,zero_mul]
      positivity
    rw [h₁]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hb.le hc.continuousOn h₂
  have hn : x ≠ 0 := fun h => by
    rw [h,ticket,zero_mul] at he
    exact (by positivity : 0 < 1/(m:ℝ)).ne he
  refine ⟨x,lt_of_le_of_ne hx.1 (Ne.symm hn),?_,he⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hx.2

theorem ticket_slack (hK : 0 < K) (hx : 0 < x) (hb : 128*K*x ≤ 1) :
    0.96745 * ticket K (2*x) < 2 * ticket K x := by
  have hu : √(2*(K*x)) ≤ 1/8 := (sqrt_le_left (by norm_num)).mpr (by linarith)
  have hl : (0.7071:ℝ) * √(2*(K*x)) ≤ √(K*x) := by
    apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith [mul_pos hK hx]
  rw [ticket,ticket,show K*(2*x) = 2*(K*x) by ring]
  have he : 0.96745 * (1+√(2*(K*x))) < 1+√(K*x) := by linarith
  linarith [mul_lt_mul_of_pos_left he hx]

theorem required (hm : 0 < m) (hr : 0 < r) (hK : 0 < K)
    (hk : K ≤ 16*log r) (hu : 1882 * log r ≤ m)
    (h : Step (Fin r × Fin m) r K) :
    0.96745*m/2 < capacity m r := by
  have hs : 128*K ≤ m*(1+√(1/128)) := by
    have h₁ : 0.08838 ≤ √(1/128:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)]
  obtain ⟨x,hx,hb,he⟩ := ticket_root hm hK hs
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hr' : ranked (blow ({univ} : Graph (Fin r)) m) univ r := by
    simpa using transversal_rank (univ : Finset (Fin r)) univ_nonempty m
  have hy : 0 < ticket K (2*x) := by unfold ticket;positivity
  have h₁ := h _ _ hr' x hx hb
  have h₂ := (price_sandwich (V:=Fin r) hm hy.le hx).1
  rw [he,h₂] at h₁
  have h₃ := allowed hm hr hy h₁
  refine lt_of_lt_of_le ((lt_div_iff₀ hy).mpr ?_) h₃
  have h₄ := ticket_slack hK hx hb
  rw [he,←mul_div_assoc,mul_one] at h₄
  have ht : 0.96745 * ticket K (2*x) * m < 2 := by
    exact (lt_div_iff₀ (by positivity : (0:ℝ) < m)).mp h₄
  linarith

end
end Flagship.Containers.Routing.Half
