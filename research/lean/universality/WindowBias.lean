import WindowRange

/-!
# Removing a bounded set of possible neighbours and counting uniform errors
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem choose_below (hΔ : 1 ≤ Δ) (s n : ℕ) :
    n.choose Δ ≤ (n-s).choose Δ + s*n^(Δ-1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h : (n-s).choose Δ ≤ (n-(s+1)).choose Δ + n^(Δ-1) := by
      by_cases hh : s < n
      · have h₀ := Nat.choose_succ_succ (n-(s+1)) (Δ-1)
        rw [show (n-(s+1)).succ = n-s by omega,
          show (Δ-1).succ = Δ by omega] at h₀
        rw [h₀,add_comm]
        exact Nat.add_le_add_left ((Nat.choose_le_pow ..).trans
          (Nat.pow_le_pow_left (Nat.sub_le ..) _)) _
      · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ s),
          Nat.sub_eq_zero_of_le (by omega : n ≤ s+1)]
    rw [Nat.succ_mul]
    omega

theorem star_lower (hΔ : 2 ≤ Δ) (hf : fans Δ S ⊆ H) (hs : S.card = s) :
    (s:ℝ)*(n-1).choose Δ ≤ H.card + (s:ℝ)^2 * n^(Δ-1) := by
  have h := card_le_card hf
  rw [fans_size,hs] at h
  have hc := (Nat.choose_le_choose Δ (Nat.sub_le n 1)).trans
    (choose_below (by omega : 1 ≤ Δ) s n)
  have ha := Nat.mul_le_mul_left s hc
  rw [Nat.mul_add,←Nat.mul_assoc,←pow_two] at ha
  exact_mod_cast (ha.trans (Nat.add_le_add_right h _))

def starError (n Δ s : ℕ) (x : ℝ) :=
  ((2:ℝ)+(2:ℝ)^(Δ+1))*s*((Real.log n+x)*fade n Δ) + (s:ℝ)^2*fade n Δ

theorem starError_zero (Δ s : ℕ) (x : ℝ) :
    Tendsto (fun n => starError n Δ s x) atTop (𝓝 0) := by
  have ha := decay_pos (Nat.succ_pos Δ)
  have h : Tendsto (fun n : ℕ => (Real.log n+x) * fade n Δ) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => Real.log n * fade n Δ) atTop (𝓝 0) := by
      refine ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [fade,rate,Real.rpow_neg (by positivity : (0:ℝ) ≤ n),div_eq_mul_inv]
    simpa only [mul_zero,zero_add,add_mul] using ht.add ((fade_zero Δ).const_mul x)
  simpa only [starError,mul_zero,zero_add] using
    (h.const_mul (((2:ℝ)+2^(Δ+1))*s)).add ((fade_zero Δ).const_mul ((s:ℝ)^2))


end
end Flagship.Containers.Routing.Universality.Pivot
