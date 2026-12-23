import DegreePacking

/-!
# Buying all edges when their length-weighted incidence sums are small
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

/-- The permissible weight at an edge decays with its size. -/
def Thin (H : Graph V) (q a b : ℝ) : Prop :=
  Packed H (fun E => b * (4*q/a)^(E.card-1))

theorem direct (hb : Based H W) (ha : 0 < a) (ha' : a ≤ 1)
    (hq : 0 < q) (ht : Thin H q a b) :
    b * (a/q) * bill q H ≤ loss (odds a) H W := by
  have hp := packing ha (by positivity) (show a/4 ≤ 1 by linarith)
    (quarter ha.le ha') hb ht
  refine le_trans (le_of_eq ?_) hp
  rw [bill_sum,mul_sum]
  apply sum_congr rfl
  intro E he
  have hn := card_pos.mpr (hb E he).1
  have hu : (4*q/a)^(E.card-1) * (a/4)^(E.card-1) = q^(E.card-1) := by
    rw [←mul_pow,show 4*q/a * (a/4) = q by field_simp]
  calc
    _ = b*a*q^(E.card-1) := by
      conv_lhs => rw [show E.card = E.card-1+1 by omega,pow_succ]
      field_simp
    _ = _ := by rw [←hu]; ring

def Bounded (H : Graph V) (d : ℕ) : Prop :=
  ∀ v, (H.filter fun E => v ∈ E).card ≤ d

theorem Bounded.sub (hd : Bounded H d) (hs : G ⊆ H) : Bounded G d :=
  fun v => (card_le_card (filter_subset_filter _ hs)).trans (hd v)

theorem from_bound (hd : Bounded H d) (he : ∀ E ∈ H, m < E.card)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (ha : 0 < a) (hx : 4*q ≤ a)
    (hw : (d:ℝ) * (b * (4*q/a)^m) ≤ 1) : Thin H q a b := by
  have hl : 0 ≤ 4*q/a := by positivity
  have hu : 4*q/a ≤ 1 := (div_le_one ha).mpr hx
  refine ⟨fun _ _ => by positivity,fun v => ?_⟩
  calc
    _ ≤ ∑ _E ∈ H with v ∈ _E, b * (4*q/a)^m := by
      refine sum_le_sum fun E h => mul_le_mul_of_nonneg_left ?_ hb
      have := he E (mem_filter.mp h).1
      exact pow_le_pow_of_le_one hl hu (by omega)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd v)) (by positivity)).trans hw

theorem capped (hm : 0 < m) (hd : Bounded H (m^m))
    (he : ∀ E ∈ H, m < E.card) (hq : 0 < q)
    (hx : 4*(m:ℝ)*q ≤ a) : Thin H q a 1 := by
  have ht : 0 < a := lt_of_lt_of_le (by positivity) hx
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  refine from_bound hd he zero_le_one hq.le ht (by nlinarith) ?_
  rw [Nat.cast_pow,one_mul,←mul_pow]
  exact pow_le_one₀ (by positivity) (by rw [←mul_div_assoc,div_le_one ht];linarith)

end
end Flagship.Containers.Routing.Degree
