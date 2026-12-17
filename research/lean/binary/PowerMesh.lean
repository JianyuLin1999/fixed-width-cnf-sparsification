import SharpTwoUpper

/-!
# Consecutive block sizes leave no asymptotic gaps
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem consecutive (K : ℕ) (hab : α < β) :
    ∀ᶠ N : ℕ in atTop, ((N:ℝ)+1)^K*α < (N:ℝ)^K*β := by
  have ht : Tendsto (fun N : ℕ => (1+(1:ℝ)/N)^K*α) atTop (𝓝 α) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)).pow K).mul_const α
  filter_upwards [ht.eventually_lt_const hab,eventually_gt_atTop 0] with N hh hp
  have hn : (0:ℝ) < N := by positivity
  have he : 1 + (1:ℝ)/N = (N+1:ℝ)/N := by field_simp
  rw [he,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hh
  rwa [mul_comm _ β]

theorem mesh {P : ℕ → Prop} (hp : ∀ᶠ N : ℕ in atTop, P N)
    (hK : 0 < K) (ha : 0 < α) (hab : α < β) :
    ∀ᶠ t : ℝ in atTop, ∃ N : ℕ, P N ∧ α*t ≤ (N:ℝ)^K ∧ (N:ℝ)^K < β*t := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hp.and (consecutive K hab))
  filter_upwards [eventually_gt_atTop ((n:ℝ)^K/α)] with t ht
  have hex : ∃ N : ℕ, α*t ≤ (N:ℝ)^K :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (α*t) |>.and
      (eventually_ge_atTop 1)).exists.imp fun N hh =>
        hh.1.trans (by simpa using pow_le_pow_right₀ (by exact_mod_cast hh.2 : (1:ℝ) ≤ N) hK)
  let N := Nat.find hex
  have he : α*t ≤ (N:ℝ)^K := Nat.find_spec hex
  have hl : n < N := by
    by_contra! h
    have hu : (N:ℝ)^K ≤ (n:ℝ)^K := by gcongr
    linarith only [hu,he,(div_lt_iff₀ ha).mp ht]
  refine ⟨N,(hn _ hl.le).1,he,?_⟩
  have hn' : (↑(N-1:ℕ):ℝ)^K < α*t :=
    lt_of_not_ge (Nat.find_min hex (by change N-1 < N; omega))
  have hh := (hn (N-1) (by omega)).2
  have heq : (↑(N-1:ℕ):ℝ)+1 = N := by exact_mod_cast (by omega : N-1+1=N)
  rw [heq] at hh
  apply lt_of_mul_lt_mul_right _ ha.le
  linarith only [hh,mul_lt_mul_of_pos_right hn' (ha.trans hab)]

theorem scale_top : Tendsto scale (𝓝[>] 0) atTop := by
  have hp := ltwo
  apply tendsto_atTop_mono' _ _ tendsto_inv_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
    bit_scale.eventually_ge_atTop (Real.log 2)] with ε he hl
  have h := he.1
  rw [scale,le_div_iff₀ (by positivity)]
  simpa [← mul_assoc,h.ne'] using hl

end
end Flagship.Binary
