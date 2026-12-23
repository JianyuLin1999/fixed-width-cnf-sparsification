import LiftDesign

/-!
# A power saving in the cost of each witness bit at all small rates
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

theorem choose_power (hd : 0 < δ) (hu : δ < 1) :
    ∃ K : ℕ, 5 ≤ K ∧ 14 ≤ δ/2*(K+2:ℝ) ∧ δ/128 ≤ (↑(4*(K+2):ℕ):ℝ)⁻¹ := by
  let K := ⌈28/δ⌉₊
  have ha : 28/δ ≤ K := Nat.le_ceil _
  have hb : (K:ℝ) < 28/δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl : 28 ≤ K*δ := (div_le_iff₀ hd).mp ha
  have hh : ((K:ℝ)-1)*δ < 28 := (lt_div_iff₀ hd).mp (by linarith)
  refine ⟨K,?_,by linarith,?_⟩
  · have hk : 5 ≤ (K:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
    exact_mod_cast hk
  rw [← one_div,le_div_iff₀ (by positivity)]
  push_cast
  linarith

theorem calibrate (hx : 0 < x) (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ h M : ℕ, ∃ (Y : Alphabet h M) (B D : ℝ),
      Prices Y B D (δ^2) ∧ D ≤ Real.exp (ε^(δ/128)) ∧
      x*(1-δ)*scale ε ≤ h ∧ (1+δ/4)*ε*h*Real.log 2 < x*Real.log B := by
  obtain ⟨K,hk,hr,hw⟩ := choose_power hd hu
  have hp := mul_pos hx (sub_pos.mpr hu)
  have hh : x*(1-δ) < x*(1-δ/2) := by nlinarith
  have hg := mesh (K := 4*(K+2))
    ((designs hk (by positivity : 0 < δ^2) (by nlinarith)).and (eventually_ge_atTop 2))
    (by omega) hp hh
  filter_upwards [scale_top.eventually hg,log_floor hp,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hg hl he
  obtain ⟨l,⟨⟨Y,hy⟩,hn⟩,hlo,hhi⟩ := hg
  have he' := he.1
  have hl' := hl.trans hlo
  have hc := fractional_price he' (by omega : 0 < 4*(K+2)) (by omega : 0 < l) hl'
  have hlow : 1/(l:ℝ) ≤ ε^(δ/128) :=
    hc.trans (Real.rpow_le_rpow_of_exponent_ge he' he.2.le hw)
  rw [pow_mul] at hlo hhi hl'
  refine ⟨_,_,Y,_,_,hy,Real.exp_le_exp.mpr hlow,by push_cast; exact hlo,?_⟩
  have hn' : 2 ≤ l^4 := hn.trans
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < l) (by decide : 1 ≤ 4))
  have hb := lower_price (by linarith : δ/2 < 1) hr hn' he' (by push_cast; exact hl')
  have ht := ltwo
  push_cast
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb hx.le)
  rw [← scale_eq he']
  have hu' : (1+δ/4)*(1-δ/2) ≤ 1-δ/2/2 := by nlinarith [sq_nonneg δ]
  have hs : 0 < scale ε :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hl) hp.le
  linarith only [mul_lt_mul_of_pos_right hhi (show 0 < (1+δ/4)*ε*Real.log 2 by positivity),
    mul_le_mul_of_nonneg_right hu' (show 0 ≤ x*scale ε*ε*Real.log 2 by positivity)]

end
end Flagship.Binary.Lift
