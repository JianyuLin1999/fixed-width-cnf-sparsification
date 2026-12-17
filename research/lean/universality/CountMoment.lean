import CountLaplace

/-!
# Upper moments by successively forcing witnesses
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
variable {V ι : Type*} [DecidableEq V]
variable {W E F X Y : Finset V} {A : ι → Finset V} {L R : Finset ι} {o : ι}
variable {g : Finset V → ℝ}

theorem amount_rec (W E : Finset V) (p : ℝ) (h : ∀ i ∈ L, A i ⊆ W) (l : ℕ) :
    coin W p (fun X => amount A L (E ∪ X)^(l+1)) =
      ∑ i ∈ L, p^(A i \ E).card * coin W p (fun X => amount A L (A i ∪ E ∪ X)^l) := by
  let f := fun i X => mark (A i \ E ⊆ X) * amount A L (E ∪ X)^l
  have h₀ (X : Finset V) : amount A L (E ∪ X)^(l+1) = ∑ i ∈ L, f i X := by
    simp only [f,←sum_mul,pow_succ']
    congr 1
    unfold amount
    refine sum_congr rfl fun i _ => ?_
    congr 1
    apply propext
    constructor
    · exact fun hs x hx => (mem_union.mp (hs (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
    exact fun hs x hx => mem_union.mpr <| or_iff_not_imp_left.mpr fun he => hs (mem_sdiff.mpr ⟨hx,he⟩)
  simp_rw [h₀]
  rw [coin_sum L W p f]
  refine sum_congr rfl fun i hi => ?_
  dsimp [f]
  rw [coin_force (sdiff_subset.trans (h _ hi))]
  congr 2
  funext X
  rw [←union_assoc,union_comm E,sdiff_union_self_eq_union]

theorem amount_moment (hp : 0 ≤ p) (hz : 0 ≤ z)
    (hw : ∀ i ∈ L, A i ⊆ W ∧ (A i).card ≤ k)
    (hb : ∀ F : Finset V, F.card ≤ l*k → ∑ i ∈ L, p^(A i \ F).card ≤ z) :
    coin W p (fun X => amount A L X ^ l) ≤ z^l := by
  suffices hg : ∀ t ≤ l, ∀ E : Finset V, E.card+t*k ≤ l*k →
      coin W p (fun X => amount A L (E ∪ X)^t) ≤ z^t by
    simpa using hg l le_rfl ∅ (by simp)
  intro t
  induction t with
  | zero => intro ht E he; simp [coin_fixed]
  | succ t ih =>
    intro ht E he
    rw [amount_rec W E p (fun i hi => (hw i hi).1),pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb E (by omega)) (pow_nonneg hz _))
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih (by omega) _ ?_)
      (pow_nonneg hp _)
    rw [Nat.succ_mul] at he
    have hu := card_union_le (A i) E
    have hi' := (hw i hi).2
    omega

theorem amount_high (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : 0 ≤ z) (hx : 0 < x)
    (hw : ∀ i ∈ L, A i ⊆ W ∧ (A i).card ≤ k)
    (hb : ∀ F : Finset V, F.card ≤ l*k → ∑ i ∈ L, p^(A i \ F).card ≤ z) :
    coin W p (fun X => mark (x ≤ amount A L X)) ≤ (z/x)^l := by
  rw [div_pow, le_div_iff₀' (pow_pos hx _),←coin_factor]
  refine le_trans (coin_mono hp hp' ?_) (amount_moment hp hz hw hb)
  intro X _
  by_cases h : x ≤ amount A L X
  · rw [mark_true h,mul_one]
    exact pow_le_pow_left₀ hx.le h _
  rw [mark_false h,mul_zero]
  exact pow_nonneg (amount_nn ..) _

end
end Flagship.Containers.Routing.Universality.Pivot
