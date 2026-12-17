import RootEscape

/-!
# Uniform obstructions with arbitrarily small price parameters
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

variable {c : ℝ}

theorem nested_obstruction (hc : 0 < c) (hb : c * chance b < b)
    (hb' : 0 < b) (he : 0 < e) :
    ∃ q : ℝ, 0 < q ∧ q < e ∧ c*q < 1 ∧
    ∃ (T : Type) (_ : DecidableEq T) (A : Graph T) (U : Finset T),
      Nested A ∧ Based A U ∧ Heavy q 1 A ∧ (∃ G, Covers G A ∧ bill q G = 1) ∧
      Real.exp (-b) < coin U (c*q) (okay A) := by
  let z := c * chance b
  obtain ⟨m,hm⟩ := exists_nat_gt (max c (max (1/e) (z*b/(b-z))))
  obtain ⟨hm₁, hm'⟩ := max_lt_iff.mp hm
  obtain ⟨hm₂,hm₃⟩ := max_lt_iff.mp hm'
  have hm₀ := hc.trans hm₁
  let q := (m:ℝ)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : m*q = 1 := mul_inv_cancel₀ hm₀.ne'
  have hp : c*q < 1 := by rwa [←hq',mul_lt_mul_iff_left₀ hq]
  have hq₂ : q < e := by
    rw [div_lt_iff₀ he] at hm₂
    apply lt_of_mul_lt_mul_left _ hm₀.le
    rwa [hq']
  let a := -Real.log (1-c*q)
  have ha : 0 ≤ a := neg_nonneg.mpr
    (Real.log_nonpos (by linarith) (by linarith [mul_pos hc hq]))
  have h₀ : chance a = c*q := by simp [chance,a,Real.exp_log (sub_pos.mpr hp)]
  have hh : chance a * chance b < chance (b*q) := by
    rw [h₀,show c*q*chance b = z*q by unfold z; ring]
    refine lt_of_lt_of_le ?_ (chance_lower (by positivity))
    rw [lt_div_iff₀ (by positivity),mul_right_comm,mul_lt_mul_iff_left₀ hq]
    rw [div_lt_iff₀ (show 0 < b-z from sub_pos.mpr hb)] at hm₃
    have h₁ := mul_lt_mul_of_pos_right hm₃ hq
    linarith [congrArg (fun w => w * (b-z)) hq']
  obtain ⟨n,hn⟩ := finite_exit ha hq hb' hh
  obtain ⟨T,dT,A,U,h,hr,hh,hg,he⟩ := nested_attainment
    (show 0 < m by exact_mod_cast hm₀) hq' n
  refine ⟨q,hq,hq₂,hp,T,dT,A,U,h,hr.base,hh,hg,?_⟩
  rw [←h₀,he _ ha,Real.exp_lt_exp,neg_lt_neg_iff]
  exact hn

end Shadow

end
end Flagship.Containers.Routing
