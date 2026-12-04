import DensityBudget
import DensityGrid
import DensityCount
import DensityRate
import DensityTransport

/-! Clause-density lower bounds for exact same-variable sparsification. -/
namespace Phase3.DensitySparsification
open StandardModel DensityGrid BlockOptions Filter

/-- The explicit symmetric grid forces exponentially many outputs under a
single total clause budget per output. Blocks may have different densities. -/
theorem grid_outputs_fraction {t k h M : ℕ} {C θ : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hstep : 0 < 1-θ/(k:ℝ)^2) (room : (k:ℝ)*C ≤ (1-θ)*(h:ℝ)^(k-1))
    (cover : DensityRate.Cover (input t k h) k ((k*h)*t) C M) :
    (1/(1-θ/(k:ℝ)^2))^t ≤ (M:ℝ) := by
  classical
  let _ : Nonempty (Label k h) := ⟨(fun _ => ⟨0,hh⟩),⟨0,hk⟩⟩
  obtain ⟨G,covers,width,size⟩ := cover
  apply DensityCount.outputs_fraction_of_pos hk hstep (fun o => words (G o))
  · intro w
    obtain ⟨o,ho⟩ := (covers _).mp (decode_legal w)
    exact ⟨o,mem_words.mpr ho⟩
  · intro o w _
    have sound v (hv : models (G o) v) := (covers v).mpr ⟨o,hv⟩
    let lost (i : Fin t) := denied (words (G o)) w i
    have count := DensityBudget.total_loss (G o) (fun z => source z.1 z.2)
      (source_injective hk) lost (missing_flip (G o) sound (width o) w)
    have cell : Fintype.card (Cell k h) = h^k := by simp [Cell]
    rw [cell] at count
    have pow : (h:ℝ)^(k-1)*h = (h:ℝ)^k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have loss : (t:ℝ)*(h:ℝ)^k ≤ (G o).card + ∑ i, ((lost i).card:ℝ) := by
      exact_mod_cast count
    have scaled := mul_le_mul_of_nonneg_right room (show 0 ≤ (h:ℝ)*t by positivity)
    have available := size o
    push_cast at available
    have share : θ*((t:ℝ)*(h:ℝ)^k) ≤ ∑ i, ((lost i).card:ℝ) := by
      rw [← pow] at loss ⊢
      linarith only [scaled,available,loss]
    change θ*((t:ℝ)*(Fintype.card (Cell k h × Fin k):ℝ)) ≤ (k:ℝ)*∑ i, ((lost i).card:ℝ)
    rw [Fintype.card_prod,cell,Fintype.card_fin]
    push_cast
    calc
      _ = (k:ℝ)*(θ*((t:ℝ)*(h:ℝ)^k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left share (Nat.cast_nonneg _)
  · exact fun o w hw => certificate (G o) (width o) w hw

/-- Using half of the input cells as guaranteed absent cells gives the
simple exponential base used in the asymptotic statements. -/
private theorem half_step {k : ℕ} (hk : 0 < k) :
    0 < 1-(1/2:ℝ)/(k:ℝ)^2 ∧ 1/(1-(1/2:ℝ)/(k:ℝ)^2) = DensityCount.base k := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have sq : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hk1
  have hs : 0 < 1-(1/2:ℝ)/(k:ℝ)^2 := sub_pos.mpr
    ((div_lt_iff₀ (by linarith : 0 < (k:ℝ)^2)).mpr (by linarith))
  refine ⟨hs,?_⟩
  unfold DensityCount.base
  field_simp

theorem grid_outputs {t k h M : ℕ} {C : ℝ} (hk : 0 < k) (hh : 0 < h)
    (room : 2*(k:ℝ)*C ≤ (h:ℝ)^(k-1))
    (cover : DensityRate.Cover (input t k h) k ((k*h)*t) C M) :
    (DensityCount.base k)^t ≤ (M:ℝ) := by
  have hs := half_step hk
  rw [← hs.2]
  exact grid_outputs_fraction hk hh hs.1 (by linarith only [room]) cover

/-- Pass from the grid to the usual numbered-variable model with the same n
and the same number of distinct clauses on each output. -/
theorem rate_fraction {k h : ℕ} {C ε θ : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hstep : 0 < 1-θ/(k:ℝ)^2) (room : (k:ℝ)*C ≤ (1-θ)*(h:ℝ)^(k-1))
    (hyp : DensityRate.SparsifiesAt k C ε) :
    Real.logb 2 (1/(1-θ/(k:ℝ)^2)) ≤ ε*((k:ℝ)*h) := by
  classical
  obtain ⟨A,p,hA,oracle⟩ := hyp
  obtain ⟨N,large⟩ := eventually_atTop.mp oracle
  have hb : 0 < 1/(1-θ/(k:ℝ)^2) := by positivity
  have res : Real.logb 2 (1/(1-θ/(k:ℝ)^2)) ≤ ε*((k*h:ℕ):ℝ) := by
    apply DensityRate.rate_of_finite (d:=k*h) (p:=p) hb hA
    filter_upwards [eventually_ge_atTop N] with t ht
    let n := (k*h)*t
    have hn : N ≤ n := ht.trans (Nat.le_mul_of_pos_left t (Nat.mul_pos hk hh))
    let e : Variable t k h ≃ Fin n := Fintype.equivFinOfCardEq (by
      simp [Variable,n,Nat.mul_comm])
    let F := input t k h
    obtain ⟨M,⟨G,covers,width,size⟩,time⟩ := large n hn (DensityTransport.rename e F)
      (DensityTransport.proper e (input_proper t k h))
      (DensityTransport.usesAll e (input_usesAll t k h))
      (DensityTransport.width e (input_width t k h))
    apply le_trans (grid_outputs_fraction (t:=t) (M:=M) hk hh hstep room _) time
    refine ⟨fun o => DensityTransport.rename e.symm (G o), ?_,
      fun o => DensityTransport.width e.symm (width o), ?_⟩
    · intro v
      have a := DensityTransport.models_rename e F (v ∘ e.symm)
      have b := covers (v ∘ e.symm)
      have H : models F v ↔ ∃ o, models (G o) (v ∘ e.symm) := by
        simpa [Function.comp_def] using a.symm.trans b
      exact H.trans (exists_congr fun o => (DensityTransport.models_rename e.symm (G o) v).symm)
    · intro o
      simpa only [DensityTransport.rename,Finset.card_map] using size o
  simpa using res

/-- For each integer side length, keep the actual available fraction of
cells. Taking the best of these bounds avoids the rounding loss. -/
theorem density_profile {k h : ℕ} {C ε : ℝ} (hk : 2 ≤ k) (hh : 0 < h)
    (hc : 0 ≤ C) (hyp : DensityRate.SparsifiesAt k C ε) :
    (h:ℝ)^(k-1)/(k:ℝ) * (1-(k:ℝ)^2*(1-(2:ℝ)^(-(ε*((k:ℝ)*h))))) ≤ C := by
  let L := (h:ℝ)^(k-1)
  let θ := 1-(k:ℝ)*C/L
  have kh : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have vol : 0 < L := pow_pos hp _
  have sq : 1 < (k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-2)]
  have one : θ ≤ 1 := sub_le_self _ (div_nonneg (mul_nonneg kp.le hc) vol.le)
  have step : 0 < 1-θ/(k:ℝ)^2 := sub_pos.mpr
    ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have room : (k:ℝ)*C ≤ (1-θ)*L := by
    dsimp [θ]
    rw [sub_sub_cancel, div_mul_cancel₀ _ vol.ne']
  have rat := rate_fraction (by omega : 0 < k) hh step room hyp
  have plus : 0 < (1:ℝ)/(1-θ/(k:ℝ)^2) := by positivity
  have exp_le : (1:ℝ)/(1-θ/(k:ℝ)^2) ≤ (2:ℝ)^(ε*((k:ℝ)*h)) := by
    calc
      _ = (2:ℝ)^(Real.logb 2 (1/(1-θ/(k:ℝ)^2))) :=
        (Real.rpow_logb (by norm_num) (by norm_num) plus).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) rat
  have prod := (div_le_iff₀ step).mp exp_le
  have back : (2:ℝ)^(-(ε*((k:ℝ)*h))) ≤ 1-θ/(k:ℝ)^2 := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
    linarith only [prod]
  have inner : θ/(k:ℝ)^2 ≤ 1-(2:ℝ)^(-(ε*((k:ℝ)*h))) := by linarith
  have theta_le := (div_le_iff₀ (sq_pos_of_pos kp)).mp inner
  have part : 1-(k:ℝ)^2*(1-(2:ℝ)^(-(ε*((k:ℝ)*h)))) ≤ (k:ℝ)*C/L := by
    dsimp only [θ] at theta_le
    linarith only [theta_le]
  have bl := (le_div_iff₀ vol).mp part
  change L/(k:ℝ)*_ ≤ C
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ kp).mpr
  linarith only [bl]

theorem rate {k h : ℕ} {C ε : ℝ} (hk : 0 < k) (hh : 0 < h)
    (room : 2*(k:ℝ)*C ≤ (h:ℝ)^(k-1)) (hyp : DensityRate.SparsifiesAt k C ε) :
    Real.logb 2 (DensityCount.base k) ≤ ε*((k:ℝ)*h) := by
  have hs := half_step hk
  rw [← hs.2]
  exact rate_fraction hk hh hs.1 (by linarith only [room]) hyp

/-- An explicit lower bound at every positive epsilon and fixed width at least two. -/
theorem explicit_lower {k : ℕ} {C ε : ℝ} (hk : 2 ≤ k) (hC : 0 ≤ C) (he : 0 < ε)
    (hyp : DensityRate.SparsifiesAt k C ε) :
    (max 0 (Real.logb 2 (DensityCount.base k)/(ε*k)-1))^(k-1)/(2*k) ≤ C :=
  DensityRate.explicit_lower hk hC he (fun _ hh room => rate (by omega) hh room hyp)

/-- A positive coefficient at width k for the inverse (k-1)-st power of epsilon. -/
theorem power_lower {k : ℕ} {C ε : ℝ} (hk : 2 ≤ k) (he : 0 < ε)
    (small : ε*k ≤ Real.logb 2 (DensityCount.base k)/2)
    (hyp : DensityRate.SparsifiesAt k C ε) :
    (Real.logb 2 (DensityCount.base k)/(2*(k:ℝ)))^(k-1)/(2*k) ≤ C*ε^(k-1) :=
  DensityRate.power_lower hk he (Real.logb_pos (by norm_num)
    (DensityCount.one_lt_base (by omega))) small (fun _ hh room => rate (by omega) hh room hyp)

/-- The constants are positive and depend only on k, uniformly over both
the precision and the claimed density. -/
theorem fixed_width {k : ℕ} (hk : 2 ≤ k) :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ C ε : ℝ, 0 < ε → ε ≤ ε₀ →
      DensityRate.SparsifiesAt k C ε → a ≤ C*ε^(k-1) := by
  let δ := Real.logb 2 (DensityCount.base k)
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hd : 0 < δ := Real.logb_pos (by norm_num) (DensityCount.one_lt_base (by omega))
  refine ⟨(δ/(2*(k:ℝ)))^(k-1)/(2*k), δ/2/k, by positivity, by positivity, ?_⟩
  intro C ε he hs hyp
  exact power_lower hk he ((le_div_iff₀ hp).mp hs) hyp

/-- The classical clause-count parameter has an explicit quadratic
obstruction at width three. -/
theorem quadratic_three {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (hyp : DensityRate.SparsifiesAt 3 C ε) :
    (max 0 (Real.logb 2 (18/17)/(ε*3)-1))^2/6 ≤ C := by
  have h := explicit_lower (by decide : 2 ≤ 3) hc he hyp
  norm_num [DensityCount.base] at h ⊢
  exact h

/-- Signed literal bounds give a corollary at every fixed width. -/
theorem occurrence_power {k D : ℕ} {ε : ℝ} (hk : 2 ≤ k) (he : 0 < ε)
    (small : ε*k ≤ Real.logb 2 (DensityCount.base k)/2)
    (hyp : DensityRate.OccurrenceSparsifiesAt k D ε) :
    (Real.logb 2 (DensityCount.base k)/(2*(k:ℝ)))^(k-1)/(4*k) ≤ (D:ℝ)*ε^(k-1) := by
  have h := power_lower hk he small (DensityRate.density_of_occurrences hyp)
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h' := (div_le_iff₀ (show (0:ℝ) < 2*k by positivity)).mp h
  apply (div_le_iff₀ (show (0:ℝ) < 4*k by positivity)).mpr
  linarith only [h']

end Phase3.DensitySparsification
