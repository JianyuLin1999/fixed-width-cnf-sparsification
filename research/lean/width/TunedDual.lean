import TunedBridge
import DualBridge

/-!
# Dual-system estimates with an independent number of labels
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Flagship.Dual Template Challenge
variable {P U : Type}

abbrev Path (k d : ℕ) := Fin (k - 1) → Row d
abbrev Edges (k d : ℕ) := Fin (k - 1) → System d (slots d)
abbrev Ends (d : ℕ) := Fin (slots d) → Row d
abbrev Seed (k d : ℕ) := Edges k d × Ends d
abbrev Reference (k d : ℕ) (U : Type) := Path k d × Row d × U

def path (z : Edges k d) (i : Fin (slots d)) : Path k d :=
  fun j => (z j).val i

lemma seed_nonempty (k d : ℕ) : (univ : Finset (Seed k d)).Nonempty := by
  obtain ⟨z,hz⟩ := systems_nonempty (q := slots d) (d := d) (by unfold slots; omega)
  exact ⟨(fun _ => ⟨z,hz⟩, fun _ => (0,0)), mem_univ _⟩

lemma specified_arithmetic (hk : 2 ≤ k) :
    (4:ℝ)^half d * (32^((k-1)*slots d) * Real.sqrt (2 * ((2:ℝ)^(100*k))⁻¹) ^ half d) ≤
      specifiedBound k d := by
  have hs : slots d ≤ 2 * half d := by unfold half; omega
  have hsq : Real.sqrt (2 * ((2:ℝ)^(100*k))⁻¹) ≤ ((2:ℝ)^(49*k))⁻¹ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀
      (by positivity) (by positivity), one_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have eh : specifiedBound k d = ((2:ℝ) ^ (20*k*half d))⁻¹ := by
    rw [specifiedBound, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
    push_cast
    rfl
  rw [eh]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq (half d)) (by positivity :
      (0:ℝ) ≤ 32^((k-1)*slots d))) (by positivity : (0:ℝ) ≤ 4^half d)) ?_
  rw [show (4:ℝ) = 2^2 by norm_num, show (32:ℝ)=2^5 by norm_num, inv_pow,
    ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← div_eq_mul_inv,
    ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have e : (k-1) * slots d ≤ k * (2 * half d) := Nat.mul_le_mul (by omega) hs
  nlinarith [Nat.mul_le_mul_right (half d) hk]

variable [Fintype U] [Nonempty U]

omit [Nonempty U] in
lemma reference_card (hk : 2 ≤ k)
    (hu : (2^(3*d))^k ≤ Fintype.card U) :
    ((height k d:ℝ) / k)^k ≤ (Fintype.card (Reference k d U) : ℝ) := by
  have hn : 0 < k := by omega
  have he : (height k d:ℝ) / k = 2 ^ (5*d) := by
    unfold height
    push_cast
    field_simp
  rw [he]
  have hrow : Fintype.card (Row d) = 2^(2*d) := by
    simp [Row,V,ZMod.card, two_mul, pow_add]
  have hl : Fintype.card (Path k d) = (2 ^ (2*d))^(k-1) := by
    unfold Path
    rw [Fintype.card_fun, Fintype.card_fin, hrow]
  unfold Reference
  rw [Fintype.card_prod, Fintype.card_prod, hl, hrow]
  have e : (2 ^ (5*d))^k ≤ (2^(2*d))^(k-1) * (2^(2*d)*Fintype.card U) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    apply le_trans _ (Nat.mul_le_mul_left _ hu)
    rw [← mul_pow, ← pow_add, show 2*d+3*d=5*d by omega]
  exact_mod_cast e

def freq (R : Reference k d U ↪ Rate.Clause (height k d)) (B : CNF (height k d))
    (y : Path k d) (a : Row d) : ℝ :=
  avg fun u => ind (R (y,a,u) ∈ B)

lemma freq_range (R : Reference k d U ↪ Rate.Clause (height k d)) (B : CNF (height k d))
    (y : Path k d) (a : Row d) : 0 ≤ freq R B y a ∧ freq R B y a ≤ 1 := by
  have he : freq R B y a = frac univ (fun u => R (y,a,u) ∈ B) := by
    rw [frac_sum, card_univ]; rfl
  rw [he]
  exact ⟨frac_nonneg _ _, frac_le_one univ_nonempty _⟩

lemma freq_mean (hk : 2 ≤ k) (hu : (2^(3*d))^k ≤ Fintype.card U)
    (R : Reference k d U ↪ Rate.Clause (height k d)) (B : CNF (height k d))
    (hb : (B.card : ℝ) ≤ 2 * blockBudget k d) :
    avg (fun y => avg (freq R B y)) ≤ 2 * ((2:ℝ)^(100*k))⁻¹ := by
  let A := univ.filter (fun x => R x ∈ B)
  have ha : A.card ≤ B.card := by
    have h : A.map R ⊆ B := by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hc
      exact (mem_filter.mp hx).2
    simpa using card_le_card h
  have he : avg (fun y => avg (freq R B y)) =
      (A.card : ℝ) / Fintype.card (Reference k d U) := by
    have aux := DualBridge.avg_pair (fun z : Reference k d U => ind (R z ∈ B))
    simp_rw [DualBridge.avg_pair (fun b : Row d × U => ind (R (_,b) ∈ B))] at aux
    rw [← show avg (fun z : Reference k d U => ind (R z ∈ B)) =
      avg (fun y => avg (freq R B y)) from aux]
    unfold avg
    apply congrArg (fun a : ℝ => a / (Fintype.card (Reference k d U):ℝ))
    refine Eq.trans ?_ (Finset.sum_boole (R := ℝ) (fun x => R x ∈ B) univ)
    exact sum_congr rfl fun x _ => by by_cases h : R x ∈ B <;> simp [ind, h]
  rw [he, div_le_iff₀ (show (0:ℝ)< Fintype.card (Reference k d U) by
    exact_mod_cast Fintype.card_pos)]
  refine le_trans (by exact_mod_cast ha : (A.card:ℝ) ≤ B.card) (hb.trans ?_)
  unfold blockBudget
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (reference_card hk hu) (by positivity)


theorem specified (hk : 2 ≤ k) (hu : (2^(3*d))^k ≤ Fintype.card U)
    (E : Seed k d → Layout k d P) (draw : U → Finset P)
    (R : Reference k d U ↪ Rate.Clause (height k d))
    (row : ∀ o : Seed k d, ∀ j u,
      positives (slot (E o) j) (draw u) = R (path o.1 j, o.2 j, u))
    (B : CNF (height k d)) (hb : (B.card:ℝ) ≤ 2 * blockBudget k d)
    (S : Finset (Fin (slots d))) (hs : S.card = half d) :
    frac univ (fun o => ∀ j ∈ S, ¬ Free (E o) draw B j) ≤ specifiedBound k d := by
  have hd : 1000 * slots d ≤ d := by unfold slots; omega
  have t := selected_rows (m := k - 1) hd S (fun _ => freq R B)
    (fun _ => freq_range R B) (2 * ((2:ℝ)^(100*k))⁻¹)
    (fun _ _ => freq_mean hk hu R B hb)
  rw [hs] at t
  apply le_trans _ (t.trans (specified_arithmetic hk))
  let A := fun o : Seed k d => ∀ j ∈ S, ¬ Free (E o) draw B j
  have he : frac univ A = avg (fun o => ind (A o)) := by
    rw [frac_sum, card_univ]; rfl
  change frac univ A ≤ _
  rw [he, DualBridge.avg_pair]
  apply avg_mono
  intro z
  apply avg_mono
  intro a
  by_cases h : A (z,a)
  · have hy (i : Fin (slots d)) (hi : i ∈ S) :
        1/4 ≤ freq R B (path z i) (a i) := by
      have hn := h i hi
      unfold Free at hn
      simp_rw [row] at hn
      unfold freq avg
      rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card U)]
      linarith
    split
    · simp [ind, h]
    · rename_i hn; exact (hn hy).elim
  · rw [show ind (A (z,a)) = 0 by simp [ind, h]]
    split <;> norm_num


end
end Flagship.Tuned
