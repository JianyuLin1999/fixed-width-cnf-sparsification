import LargeTail

/-!
# Absolute error budgets for the typical lower bound

The probes need to discover all but O(r) edges of a typical member,
rather than all but a small constant fraction.  A large fixed coefficient
on r pays for conditioning all the probes to be true solutions.
-/
namespace Typical.Signal
open Finset Filter Induced
open scoped Classical Topology
noncomputable section
variable {n k : ℕ} {A α δ ε : ℝ}

def price (A r : ℝ) := Real.exp (-(A*r))
def quota (d ε : ℝ) (V : ℕ) : ℕ := ⌈(d-ε/4)*V⌉₊
def allowance (z : ℝ) (V : ℕ) : ℕ := ⌊z*V⌋₊
def probesNeeded (V L : ℕ) := 4*V / (L+1)
def slope (A ε : ℝ) := 16*A/(ε*Real.log 2)
def limit (A ε r : ℝ) : ℕ := ⌊slope A ε*r⌋₊

theorem choose_tolerance (he : 0 < ε) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1/2 ∧ entropy z ≤ ε/4 := by
  have hc : Continuous entropy := by
    have h₁ : Continuous (fun x : ℝ => Real.negMulLog (1-x)) :=
      Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)
    have heq : entropy = fun z => Real.negMulLog z / Real.log 2 +
        Real.negMulLog (1-z) / Real.log 2 := by
      funext z
      unfold entropy Real.negMulLog Real.logb
      ring
    rw [heq]
    exact (Real.continuous_negMulLog.div_const _).add (h₁.div_const _)
  have hz : entropy 0 = 0 := by simp [entropy,Real.logb]
  have h : ∀ᶠ z in 𝓝[>] (0:ℝ), entropy z < ε/4 :=
    ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by rw [hz]; positivity))
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨z,hz₀,hz₁,hz₂⟩ := (hp.and
    (((eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds).and h)).exists
  exact ⟨z,hz₀,hz₁.le,hz₂.le⟩

theorem probe_count (V L : ℕ) :
    4 * V ≤ (probesNeeded V L + 1) * (L + 1) := by
  rw [probesNeeded,mul_comm (_+1) (L+1)]
  exact (Nat.lt_mul_div_succ _ (Nat.succ_pos L)).le

theorem slope_pos (ha : 0 < A) (he : 0 < ε) : 0 < slope A ε := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold slope
  positivity

theorem conditioning (ha : 0 < A) (he : 0 < ε) {r : ℝ} (V : ℕ) :
    (2:ℝ)^(-(ε/4 * V)) ≤ price A r ^ probesNeeded V (limit A ε r) := by
  let v := probesNeeded V (limit A ε r)
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : slope A ε*r < ((limit A ε r+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hv : (v:ℝ)*(slope A ε*r) ≤ 4*V := by
    apply (mul_le_mul_of_nonneg_left hstep.le (Nat.cast_nonneg v)).trans
    exact_mod_cast Nat.div_mul_le_self (4*V) (limit A ε r+1)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), price,
    ← Real.exp_nat_mul, Real.exp_le_exp]
  change _ ≤ (v:ℝ) * -(A*r)
  have hid : slope A ε * (ε * Real.log 2) = 16*A := by
    unfold slope
    field_simp
  have hh := mul_le_mul_of_nonneg_right hv (mul_pos he ht).le
  nlinarith [congrArg (fun x : ℝ => (v:ℝ) * r * x) hid]

end
end Typical.Signal
namespace Typical.Signal
open Finset Filter Induced
open scoped Classical Topology
noncomputable section
variable {n k : ℕ} {A α δ ε z d : ℝ} {M : ℕ → ℕ}

/-- An arbitrary fixed slack above the rate makes the total
contribution of low-precision or low-recall pieces negligible. -/
theorem fee_vanish (hk : 2 ≤ k) (ha : α < A)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    Tendsto (fun n => (M n:ℝ) * price A (scale k n)) atTop (𝓝 0) := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have ht := (Real.tendsto_exp_atTop.comp
    ((scale_top hk).const_mul_atTop (sub_pos.mpr hba))).inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    unfold price
    positivity
  filter_upwards [rate.eventually_lt_const hb,(scale_top hk).eventually_gt_atTop 0]
    with n h hn
  change _ ≤ (Real.exp ((A-b)*scale k n))⁻¹
  by_cases hm : M n = 0
  · simp only [hm,Nat.cast_zero,zero_mul]
    positivity
  have hmp : (0:ℝ) < M n := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hl : Real.log (M n) < b * scale k n := (div_lt_iff₀ hn).mp h
  unfold price
  rw [← Real.exp_log hmp, ← Real.exp_add, ← Real.exp_neg, Real.exp_le_exp]
  linarith

theorem cheap (hk : 2 ≤ k) (ha : α < A) (hd : δ < 1)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    ∀ᶠ n in atTop, (M n:ℝ) * (price A (scale k n) + price A (scale k n) * (1+δ)) < 1-δ := by
  have ht := (fee_vanish hk ha rate).mul_const (2+δ)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr hd)] with n h
  linarith

def setup (n k : ℕ) (A ε z d ζ ρ : ℝ) (p : ℕ)
    (R : Graph n k → Graph n k) : Parameters n k :=
  let V := n.choose k
  let r := scale k n
  let L := limit A ε r
  ⟨p, probesNeeded V L, L, ⌈(L:ℝ)/ζ⌉₊, quota d ε V, allowance z V,
    price A r, price A r, ζ, ρ, z, R⟩

theorem valid (hk : 2 ≤ k) (hα : 0 ≤ α) (ha : α < A) (hd : δ < 1)
    (he : 0 < ε) (hz : 0 < z) (hz' : z ≤ 1/2) (hh : entropy z ≤ ε/4)
    {ζ : ℝ} (ht : 0 < ζ) (ρ : ℝ) (p : ℕ)
    (R : ∀ n, Graph n k → Graph n k)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    ∀ᶠ n in atTop, (setup n k A ε z (Real.exp (-(k:ℝ)*α)) ζ ρ p (R n)).Valid
      (M n) δ (Real.exp (-(k:ℝ)*α)) ε := by
  have hd₁ : Real.exp (-(k:ℝ)*α) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp) hα)
  filter_upwards [cheap hk ha hd rate] with n hc
  refine ⟨(Real.exp_pos _).le,Real.exp_pos _,hc,probe_count _ _,ht.le,?_,?_,
    Nat.le_ceil _,hz,hz',Nat.floor_le (by positivity),hh,conditioning (hα.trans_lt ha) he _⟩
  · change (limit A ε (scale k n):ℝ) ≤ ζ * (⌈(limit A ε (scale k n):ℝ)/ζ⌉₊:ℝ)
    rw [mul_comm]; exact (div_le_iff₀ ht).mp (Nat.le_ceil _)
  · exact Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) (by linarith))

def fails (P : Graph n k → Prop) : Finset (Graph n k) := univ.filter (fun H => ¬ P H)
def WHP (k : ℕ) (P : ∀ n, Graph n k → Prop) : Prop :=
  Tendsto (fun n => prob (fails (P n))) atTop (𝓝 0)

theorem prob_nonneg {E : Type*} [Fintype E] (H : Finset (Finset E)) :
    0 ≤ prob H := by unfold prob; positivity

theorem prob_mono {E : Type*} [Fintype E] {H G : Finset (Finset E)} (h : H ⊆ G) :
    prob H ≤ prob G :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (by positivity)

theorem prob_union {E : Type*} [Fintype E] (H G : Finset (Finset E)) :
    prob (H ∪ G) ≤ prob H + prob G := by
  rw [prob,prob,prob,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)

theorem WHP.mono {P Q : ∀ n, Graph n k → Prop} (hp : WHP k P)
    (h : ∀ᶠ n : ℕ in atTop, ∀ H, P n H → Q n H) : WHP k Q := by
  unfold WHP at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  filter_upwards [h] with n hn
  apply prob_mono
  intro H hH
  exact mem_filter.mpr ⟨mem_univ _,mt (hn H) (mem_filter.mp hH).2⟩

theorem WHP.and {P Q : ∀ n, Graph n k → Prop} (hp : WHP k P) (hq : WHP k Q) :
    WHP k (fun n H => P n H ∧ Q n H) := by
  unfold WHP at *
  have hh := hp.add hq
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  filter_upwards with n
  apply le_trans _ (prob_union _ _)
  apply prob_mono
  intro H hH
  simp only [fails,mem_filter,mem_univ,true_and,mem_union] at *
  tauto

/-- The order of quantifiers matters. R is chosen before the host
and is the same map for every dictionary. -/
def Reads (k : ℕ) (A ε d z : ℝ) (R : ∀ n, Graph n k → Graph n k) : Prop :=
  WHP k fun n H => Recovers (edges n k) (R n) (price A (scale k n))
    (limit A ε (scale k n)) (quota d ε (n.choose k)) (allowance z (n.choose k)) H

theorem reduced (hk : 2 ≤ k) (hα : 0 ≤ α) (ha : α < A)
    (hd : 0 ≤ δ) (hd' : δ < 1) (he : 0 < ε)
    (hz : 0 < z) (hz' : z ≤ 1/2) (hh : entropy z ≤ ε/4)
    {R : ∀ n, Graph n k → Graph n k}
    (hread : Reads k A ε (Real.exp (-(k:ℝ)*α)) z R)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α))
    (D : ∀ n, Dictionary n)
    (budget : ∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
      (2 : ℝ)^((Real.exp (-(k : ℝ)*α)-ε) * n.choose k)) :
    Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 0) := by
  have hp : 0 < k := by omega
  have hu := Tendsto.add (show Tendsto _ _ _ from
    (show WHP k _ from hread)) (gap_tendsto hp he)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  have ht := (choose_tendsto hp).const_mul_atTop he
  filter_upwards [valid hk hα ha hd' he hz hz' hh (show (0:ℝ)<1 by norm_num) 0 k R rate,
    budget, ht.eventually (eventually_ge_atTop 8)] with n h hb hs
  let t := setup n k A ε z (Real.exp (-(k:ℝ)*α)) 1 0 k (R n)
  exact dictionary_gap (edges n k) (R n) (D n) h.recall_nonneg h.precision hd h.pieces
    (v := t.v) (L := t.L) (by rw [edge_count]; exact h.sampling)
    (empty_clique hp) (q := t.q) (by rw [edge_count]; exact h.feasible)
    hz hz' (e := t.e) (by rw [edge_count]; exact h.errors) hb h.conditioning
    (g := ε/8 * n.choose k) (by
      rw [edge_count]
      have hv : (Real.exp (-(k:ℝ)*α) - ε/4) * n.choose k ≤ (t.q:ℝ) := h.revealed
      linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (n.choose k) (α:=ℝ))])

end
end Typical.Signal
