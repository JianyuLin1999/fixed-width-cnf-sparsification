import ProbeRates

/-!
# Exponential moments for disjoint sets of required edges

All sums here are over the original uniform finite sample space.
No measure-theoretic independence assumptions are used.
-/
namespace Typical.Trials
open Finset Signal
open scoped Classical
noncomputable section
variable {E I : Type*} [Fintype E] [DecidableEq E]
variable {d : ℕ} {s : Finset I} {U : I → Finset E}

def hosts (F : Finset E) := (univ : Finset (Finset E)).filter (F ⊆ ·)

@[simp] theorem mem_hosts {F H : Finset E} : H ∈ hosts F ↔ F ⊆ H := by simp [hosts]

theorem card_hosts (F : Finset E) :
    (hosts F).card = 2^(Fintype.card E - F.card) := by
  have he : hosts F = ((univ \ F).powerset).image (F ∪ ·) := by
    ext H
    rw [mem_hosts]
    constructor
    · intro hs
      exact mem_image.mpr ⟨H \ F,mem_powerset.mpr
        (sdiff_subset_sdiff (subset_univ _) Subset.rfl),union_sdiff_of_subset hs⟩
    · intro h
      obtain ⟨T,_,rfl⟩ := mem_image.mp h
      exact subset_union_left
  rw [he,card_image_of_injOn,card_powerset,card_sdiff_of_subset (subset_univ _),card_univ]
  intro T ht T' ht' h
  have h₁ : Disjoint F T := disjoint_sdiff.mono_right (mem_powerset.mp ht)
  have h₂ : Disjoint F T' := disjoint_sdiff.mono_right (mem_powerset.mp ht')
  have hh : (F ∪ T) \ F = (F ∪ T') \ F := congrArg (fun W => W \ F) h
  rwa [union_sdiff_cancel_left h₁,union_sdiff_cancel_left h₂] at hh

theorem cast_card_hosts (F : Finset E) :
    ((hosts F).card:ℝ) = 2^(Fintype.card E) / 2^F.card := by
  rw [card_hosts, Nat.cast_pow,Nat.cast_ofNat,eq_div_iff (by positivity),← pow_add,
    Nat.sub_add_cancel (card_le_univ F)]

def successes (s : Finset I) (U : I → Finset E) (H : Finset E) : Finset I :=
  s.filter fun i => U i ⊆ H

omit [Fintype E] in
theorem successes_exp (s : Finset I) (U : I → Finset E) (H : Finset E) (t : ℝ) :
    Real.exp (t * (successes s U H).card) =
      ∑ W ∈ s.powerset, if W.biUnion U ⊆ H then (Real.exp t - 1)^W.card else 0 := by
  have he : Real.exp (t * (successes s U H).card) =
      ∏ i ∈ s, (1 + if U i ⊆ H then Real.exp t - 1 else 0) := by
    rw [mul_comm,Real.exp_nat_mul,← prod_const,successes,prod_filter]
    refine prod_congr rfl fun i _ => ?_
    split <;> ring
  rw [he,prod_one_add]
  refine sum_congr rfl fun W _ => ?_
  simp only [prod_ite_zero,prod_const,biUnion_subset]

theorem mgf_eq (hu : ∀ i ∈ s, (U i).card = d)
    (hp : (↑s : Set I).PairwiseDisjoint U) (t : ℝ) :
    (∑ H : Finset E, Real.exp (t * (successes s U H).card)) =
      2^(Fintype.card E) * (1 + (Real.exp t - 1)/2^d)^s.card := by
  have hsum : (1 + (Real.exp t - 1)/2^d)^s.card =
      ∑ W ∈ s.powerset, ((Real.exp t - 1)/2^d)^W.card := by
    simpa only [prod_const] using prod_one_add (f := fun _ : I => (Real.exp t-1)/2^d) s
  simp_rw [successes_exp]
  rw [sum_comm,hsum,mul_sum]
  refine sum_congr rfl fun W hw => ?_
  have hs := mem_powerset.mp hw
  have hn : (W.biUnion U).card = d*W.card := by
    rw [card_biUnion (hp.subset (show (↑W:Set I) ⊆ ↑s from hs)),
      sum_congr rfl (show ∀ i ∈ W, (U i).card = d from fun i hi => hu i (hs hi)),sum_const]
    simp [mul_comm]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((hosts (W.biUnion U)).card:ℝ) * _ = _
  rw [cast_card_hosts,hn,pow_mul,div_pow]
  ring

theorem mgf_le (hu : ∀ i ∈ s, (U i).card = d)
    (hp : (↑s : Set I).PairwiseDisjoint U) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ H : Finset E, Real.exp (t * (successes s U H).card)) ≤
      2^(Fintype.card E) * Real.exp ((t+t^2) * (s.card / (2:ℝ)^d)) := by
  have h0 : 0 ≤ 1 + (Real.exp t - 1)/2^d := by
    have hl : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ (by positivity)]
    linarith [Real.exp_pos t]
  have h1 : (Real.exp t - 1)/2^d ≤ (t+t^2)/2^d := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2]
  rw [mgf_eq hu hp, show (t+t^2) * (s.card / (2:ℝ)^d) =
    (s.card:ℝ) * ((t+t^2)/2^d) by ring, Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ h0
  exact le_trans (add_le_add_right h1 1) (by rw [add_comm]; exact Real.add_one_le_exp _)

theorem prob_biUnion (A : Finset I) (B : I → Finset (Finset E)) :
    prob (A.biUnion B) ≤ ∑ i ∈ A, prob (B i) := by
  unfold prob
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)

theorem prob_all (A : Finset I) (P : Finset E → I → Prop) {u : ℝ}
    (h : ∀ i ∈ A, prob (univ.filter fun H => ¬ P H i) ≤ u) :
    prob (univ.filter fun H => ¬ ∀ i ∈ A, P H i) ≤ (A.card:ℝ)*u := by
  let B := fun i => univ.filter fun H => ¬ P H i
  have hs : (univ.filter fun H => ¬ ∀ i ∈ A, P H i) ⊆ A.biUnion B := by
    intro H hH
    have hu := (mem_filter.mp hH).2
    push Not at hu
    obtain ⟨i,hi,hp⟩ := hu
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  refine (prob_mono hs).trans ((prob_biUnion A B).trans ?_)
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul A (fun i => prob (B i)) u h

omit [DecidableEq E] in
theorem markov (A : Finset (Finset E)) (f : Finset E → ℝ)
    (hf : ∀ H, 0 ≤ f H) {u : ℝ}
    (h : ∀ H ∈ A, u ≤ f H) :
    prob A * u ≤ (∑ H : Finset E, f H) / 2^(Fintype.card E) := by
  rw [prob,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ _H ∈ A, u := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ H ∈ A, f H := sum_le_sum h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun H _ _ => hf H)

theorem exp_markov (hu : ∀ i ∈ s, (U i).card = d)
    (hp : (↑s : Set I).PairwiseDisjoint U) {t : ℝ} (ht : |t| ≤ 1)
    (A : Finset (Finset E)) {u : ℝ}
    (h : ∀ H ∈ A, u ≤ t * (successes s U H).card) :
    prob A ≤ Real.exp ((t+t^2) * (s.card / (2:ℝ)^d) - u) := by
  have hs := markov A (fun H => Real.exp (t * (successes s U H).card))
    (fun _ => (Real.exp_pos _).le) (fun H hH => Real.exp_le_exp.mpr (h H hH))
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  apply hs.trans
  rw [div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^_)]
  exact mgf_le hu hp ht

end
end Typical.Trials
