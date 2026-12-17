import Dual
import Bridge

/-! # A dual-system seed for the specified-slot field of Template.Block -/

noncomputable section
namespace Flagship.DualBridge

open Finset Flagship.Dual Template Rate Challenge
open scoped Classical

abbrev Path (k : ℕ) := Fin (k - 1) → Row k
abbrev Edges (k : ℕ) := Fin (k - 1) → System k (slots k)
abbrev Ends (k : ℕ) := Fin (slots k) → Row k
abbrev Seed (k : ℕ) := Edges k × Ends k
abbrev Reference (k : ℕ) (U : Type) := Path k × Row k × U

variable {k : ℕ} {P U : Type}

def path (z : Edges k) (i : Fin (slots k)) : Path k :=
  fun j => (z j).val i

lemma seed_nonempty (k : ℕ) : (univ : Finset (Seed k)).Nonempty := by
  obtain ⟨z,hz⟩ := systems_nonempty (q := slots k) (d := k) (by unfold slots; omega)
  exact ⟨(fun _ => ⟨z,hz⟩, fun _ => (0,0)), mem_univ _⟩

lemma avg_pair {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div, mul_comm]

lemma specified_arithmetic (hk : 2000 ≤ k) :
    (4:ℝ)^half k * (32^((k-1)*slots k) * Real.sqrt (2 * ((2:ℝ)^(100*k))⁻¹) ^ half k) ≤
      specifiedBound k := by
  have hs : slots k ≤ 2 * half k := by unfold half; omega
  have hsq : Real.sqrt (2 * ((2:ℝ)^(100*k))⁻¹) ≤ ((2:ℝ)^(49*k))⁻¹ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀
      (by positivity) (by positivity), one_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have eh : specifiedBound k = ((2:ℝ) ^ (20*k*half k))⁻¹ := by
    rw [specifiedBound, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
    push_cast
    rfl
  rw [eh]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq (half k)) (by positivity :
      (0:ℝ) ≤ 32^((k-1)*slots k))) (by positivity : (0:ℝ) ≤ 4^half k)) ?_
  rw [show (4:ℝ) = 2^2 by norm_num, show (32:ℝ)=2^5 by norm_num, inv_pow,
    ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← div_eq_mul_inv,
    ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have e : (k-1) * slots k ≤ k * (2 * half k) := Nat.mul_le_mul (by omega) hs
  nlinarith [Nat.mul_le_mul_right (half k) hk]

variable [Fintype U] [Nonempty U]

omit [Nonempty U] in
lemma reference_card (hk : 2000 ≤ k)
    (hu : (2^(3*k))^k ≤ Fintype.card U) :
    ((height k:ℝ) / k)^k ≤ (Fintype.card (Reference k U) : ℝ) := by
  have hn : 0 < k := by omega
  have he : (height k:ℝ) / k = 2 ^ (5*k) := by
    unfold height
    push_cast
    field_simp
  rw [he]
  have hrow : Fintype.card (Row k) = 2^(2*k) := by
    simp [Row,V,ZMod.card, two_mul, pow_add]
  have hl : Fintype.card (Path k) = (2 ^ (2*k))^(k-1) := by
    unfold Path
    rw [Fintype.card_fun, Fintype.card_fin, hrow]
  unfold Reference
  rw [Fintype.card_prod, Fintype.card_prod, hl, hrow]
  have e : (2 ^ (5*k))^k ≤ (2^(2*k))^(k-1) * (2^(2*k)*Fintype.card U) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    apply le_trans _ (Nat.mul_le_mul_left _ hu)
    rw [← mul_pow, ← pow_add, show 2*k+3*k=5*k by omega]
  exact_mod_cast e

def freq (R : Reference k U ↪ Rate.Clause (height k)) (B : CNF (height k))
    (y : Path k) (a : Row k) : ℝ :=
  avg fun u => ind (R (y,a,u) ∈ B)

lemma freq_range (R : Reference k U ↪ Rate.Clause (height k)) (B : CNF (height k))
    (y : Path k) (a : Row k) : 0 ≤ freq R B y a ∧ freq R B y a ≤ 1 := by
  have he : freq R B y a = frac univ (fun u => R (y,a,u) ∈ B) := by
    rw [frac_sum, card_univ]; rfl
  rw [he]
  exact ⟨frac_nonneg _ _, frac_le_one univ_nonempty _⟩

lemma freq_mean (hk : 2000 ≤ k) (hu : (2^(3*k))^k ≤ Fintype.card U)
    (R : Reference k U ↪ Rate.Clause (height k)) (B : CNF (height k))
    (hb : (B.card : ℝ) ≤ 2 * blockBudget k) :
    avg (fun y => avg (freq R B y)) ≤ 2 * ((2:ℝ)^(100*k))⁻¹ := by
  let A := univ.filter (fun x => R x ∈ B)
  have ha : A.card ≤ B.card := by
    have h : A.map R ⊆ B := by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hc
      exact (mem_filter.mp hx).2
    simpa using card_le_card h
  have he : avg (fun y => avg (freq R B y)) =
      (A.card : ℝ) / Fintype.card (Reference k U) := by
    have aux := avg_pair (fun z : Reference k U => ind (R z ∈ B))
    simp_rw [avg_pair (fun b : Row k × U => ind (R (_,b) ∈ B))] at aux
    rw [← show avg (fun z : Reference k U => ind (R z ∈ B)) =
      avg (fun y => avg (freq R B y)) from aux]
    unfold avg
    apply congrArg (fun a : ℝ => a / (Fintype.card (Reference k U):ℝ))
    refine Eq.trans ?_ (Finset.sum_boole (R := ℝ) (fun x => R x ∈ B) univ)
    exact sum_congr rfl fun x _ => by by_cases h : R x ∈ B <;> simp [ind, h]
  rw [he, div_le_iff₀ (show (0:ℝ)< Fintype.card (Reference k U) by
    exact_mod_cast Fintype.card_pos)]
  refine le_trans (by exact_mod_cast ha : (A.card:ℝ) ≤ B.card) (hb.trans ?_)
  unfold blockBudget
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (reference_card hk hu) (by positivity)


theorem specified (hk : 2000 ≤ k) (hu : (2^(3*k))^k ≤ Fintype.card U)
    (E : Seed k → Layout k P) (draw : U → Finset P)
    (R : Reference k U ↪ Rate.Clause (height k))
    (row : ∀ o : Seed k, ∀ j u,
      positives (slot (E o) j) (draw u) = R (path o.1 j, o.2 j, u))
    (B : CNF (height k)) (hb : (B.card:ℝ) ≤ 2 * blockBudget k)
    (S : Finset (Fin (slots k))) (hs : S.card = half k) :
    frac univ (fun o => ∀ j ∈ S, ¬ Free (E o) draw B j) ≤ specifiedBound k := by
  have hd : 1000 * slots k ≤ k := by unfold slots; omega
  have t := selected_rows (m := k - 1) hd S (fun _ => freq R B)
    (fun _ => freq_range R B) (2 * ((2:ℝ)^(100*k))⁻¹)
    (fun _ _ => freq_mean hk hu R B hb)
  rw [hs] at t
  apply le_trans _ (t.trans (specified_arithmetic hk))
  let A := fun o : Seed k => ∀ j ∈ S, ¬ Free (E o) draw B j
  have he : frac univ A = avg (fun o => ind (A o)) := by
    rw [frac_sum, card_univ]; rfl
  change frac univ A ≤ _
  rw [he, avg_pair]
  apply avg_mono
  intro z
  apply avg_mono
  intro a
  by_cases h : A (z,a)
  · have hy (i : Fin (slots k)) (hi : i ∈ S) :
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

end Flagship.DualBridge
