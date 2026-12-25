import MixExamples

/-!
# No smaller universal factor for fractional comparisons of log avoidance
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable [NeZero r]

omit [NeZero r] in
theorem strict_ratio (hr : 0 < (r:ℝ)) (hc : 0 ≤ c) (hl : c < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ c < r*(1-ε)^2 := by
  let ε := ((r:ℝ)-c)/(4*r)
  have he : ε*(4*r) = (r:ℝ)-c := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε,div_pos (by linarith) (by positivity),?_,?_⟩
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  nlinarith only [he,hl,mul_nonneg hr.le (sq_nonneg ε)]

theorem sharp (ht : 0 < t) (hc : 0 ≤ c) (hl : c < r) :
    ∃ (m : ℕ) (H : Graph (Word r m)) (P : Fin m → Graph (Word r m)) (a : Fin m → ℝ),
    (∀ i, 0 < a i ∧ P i ⊆ H) ∧ (∀ E ∈ H, E.Nonempty ∧ E.card ≤ r ∧
      1 ≤ ∑ i with E ∈ P i, a i) ∧
    c*(∑ i, a i * loss univ (fun _ => coin t) (P i)) < loss univ (fun _ => coin t) H := by
  have hr : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  obtain ⟨ε,he,hu,hc'⟩ := strict_ratio hr hc hl
  obtain ⟨m,H,P,hm,hh,_,h₀,h₁⟩ := sharp_examples (r:=r) one_pos le_rfl ht he
  let N : ℝ := Fintype.card (Word r m)
  have hn : 0 < N := by unfold N; positivity
  have hp := sub_pos.mpr hu
  have hx : 0 < (1-ε)*m := by positivity
  refine ⟨m,H,P,fun _ => 1/((1-ε)*m),fun i => ⟨by positivity,(h₁ i).1⟩,?_,?_⟩
  · intro E h
    obtain ⟨hy,hz,hw⟩ := hh E h
    refine ⟨hy,hz,?_⟩
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    exact (one_le_div hx).mpr hw
  refine lt_of_lt_of_le ?_ h₀
  have hx' := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h₁ i).2.1 (by positivity : 0 ≤ 1/((1-ε)*m)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hx'
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx' hc) ?_
  change c*((m:ℝ)*(1/((1-ε)*m)*(t/r*N))) < (1-ε)*t*N
  have hs := mul_lt_mul_of_pos_right hc' (mul_pos ht hn)
  field_simp
  nlinarith only [hs,hc']

end
end Flagship.Containers.Routing.Rounding.Mixture
