import SampleRoom

/-! Integer density and budget estimates for s=3u. -/
namespace Phase9.DensityScale
theorem triples_lower (h : ℕ) (hh : 4≤h) : h^3 ≤ 48*(h.choose 3) := by
  have lo := Nat.pow_le_choose (α:=ℚ) 3 h
  have cast := (div_le_iff₀ (by positivity : (0:ℚ)<(3).factorial)).mp lo
  have n : (h+1-3)^3 ≤ h.choose 3*(3).factorial := by exact_mod_cast cast
  have b : h≤2*(h+1-3) := by omega
  calc
    _ ≤ (2*(h+1-3))^3 := Nat.pow_le_pow_left b _
    _ = 8*(h+1-3)^3 := by ring
    _ ≤ 8*(h.choose 3*(3).factorial) := Nat.mul_le_mul_left 8 n
    _ = _ := by norm_num [Nat.factorial]; ring

theorem parameters (u : ℕ) (hu : 512≤u) :
    8≤3*u ∧ 3*u≤u^16/2 ∧
    2*u^44*(3*u).choose 3 ≤ (u^16).choose 3 ∧
    4*((u^16)^2/256)*u^16 ≤ (u^16).choose 3 := by
  have up : 0<u := by omega
  have power (k : ℕ) (hk : 0<k) : u≤u^k := by
    simpa using Nat.pow_le_pow_right up (show 1≤k by omega)
  have h := power 16 (by decide)
  have factor : 6*u≤u^16 := by
    calc
      _ ≤ u^15*u := Nat.mul_le_mul_right _ (by have := power 15 (by decide); omega)
      _ = _ := by rw [←pow_succ]
  have low := triples_lower (u^16) (by omega)
  have high : 6*((3*u).choose 3) ≤ (3*u)^3 := by
    have c := Nat.choose_le_pow_div (α:=ℚ) 3 (3*u)
    have d := (le_div_iff₀ (by positivity : (0:ℚ)<(3).factorial)).mp c
    norm_num [Nat.factorial] at d
    exact_mod_cast (show ((6:ℕ):ℚ)*((3*u).choose 3) ≤ ((3*u:ℕ):ℚ)^3 by norm_cast at d ⊢; omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · have a : 6*(48*(2*u^44*(3*u).choose 3)) ≤ 6*(48*((u^16).choose 3)) := by
      calc
        _ = 96*u^44*(6*(3*u).choose 3) := by ring
        _ ≤ 96*u^44*(3*u)^3 := Nat.mul_le_mul_left _ high
        _ = 6*(432*u^47) := by ring
        _ ≤ 6*(u*u^47) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ (by omega))
        _ = 6*(u^16)^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left 6 low
    omega
  · have short := Nat.div_mul_le_self ((u^16)^2) 256
    have a : 48*(4*((u^16)^2/256)*u^16) ≤48*((u^16).choose 3) := by
      calc
        _ ≤ ((u^16)^2/256*256)*u^16 := by nlinarith [Nat.mul_le_mul_right (u^16) (Nat.mul_le_mul_left ((u^16)^2/256) (by decide : 192≤256))]
        _ ≤ (u^16)^2*u^16 := Nat.mul_le_mul_right _ short
        _ = (u^16)^3 := by ring
        _ ≤ _ := low
    omega
end Phase9.DensityScale
