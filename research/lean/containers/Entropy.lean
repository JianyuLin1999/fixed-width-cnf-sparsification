import Bernoulli

/-!
# A weighted entropy inequality for finite downsets

The proof splits the family at one vertex. Downward closure orders the two
section masses. Convexity of x log x then bounds the cost of the split.
-/

noncomputable section
namespace Flagship.Containers

open Finset
open scoped Classical

/-- The middle points A and B+D exchange their coefficients when written
as convex combinations of B and A+D. This includes B = 0. -/
private theorem xlogx_split {A B D : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hD : 0 ≤ D) :
    A * Real.log A + (B+D) * Real.log (B+D) ≤
      B * Real.log B + (A+D) * Real.log (A+D) := by
  rcases eq_or_lt_of_le hBA with h | h
  · rw [h]
  have hden : 0 < A - B + D := by linarith
  let u := D / (A - B + D)
  let v := (A - B) / (A - B + D)
  have hu : 0 ≤ u := div_nonneg hD hden.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr h.le) hden.le
  have huv : u + v = 1 := by
    unfold u v
    field_simp
    ring
  have h₁ : u * B + v * (A+D) = A := by
    unfold u v
    field_simp
    ring
  have h₂ : v * B + u * (A+D) = B+D := by
    unfold u v
    field_simp
    ring
  have hl : B ∈ Set.Ici (0 : ℝ) := hB
  have hr : A+D ∈ Set.Ici (0 : ℝ) := show 0 ≤ A+D by linarith
  have hi := Real.convexOn_mul_log.2 hl hr hu hv huv
  have hj := Real.convexOn_mul_log.2 hl hr hv hu (by rw [add_comm, huv])
  simp only [smul_eq_mul, h₁, h₂] at hi hj
  refine (add_le_add hi hj).trans (le_of_eq ?_)
  calc
    _ = (u+v) * (B * Real.log B + (A+D) * Real.log (A+D)) := by ring
    _ = _ := by rw [huv,one_mul]

theorem entropy_step {A B t : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (ht : 0 ≤ t) :
    A * Real.log A + t * (B * Real.log B) + (1+t) * Real.log (1+t) * B ≤
      (A+t*B) * Real.log (A+t*B) := by
  rcases eq_or_lt_of_le hB with h | h
  · subst B
    simp
  have hc := xlogx_split hB hBA (mul_nonneg ht hB)
  rw [show B+t*B = (1+t)*B by ring,
    Real.log_mul (by positivity : 1+t ≠ 0) h.ne'] at hc
  linarith

variable {V : Type*}

def downWeight (t : ℝ) (P : Finset V → Prop) (Y : Finset V) : ℝ :=
  if P Y then t^Y.card else 0

def downMass (t : ℝ) (P : Finset V → Prop) (W : Finset V) : ℝ :=
  ∑ Y ∈ W.powerset, downWeight t P Y

def downMoment (t : ℝ) (P : Finset V → Prop) (W : Finset V) : ℝ :=
  ∑ Y ∈ W.powerset, downWeight t P Y * (Y.card : ℝ)

private theorem down_nonneg {t : ℝ} (ht : 0 ≤ t) (P : Finset V → Prop) (Y : Finset V) :
    0 ≤ downWeight t P Y := by unfold downWeight; split <;> positivity

private theorem down_weight_insert [DecidableEq V] {i : V} {Y : Finset V}
    (hi : i ∉ Y) (t : ℝ) (P : Finset V → Prop) :
    downWeight t P (insert i Y) = t * downWeight t (fun S => P (insert i S)) Y := by
  by_cases h : P (insert i Y) <;>
    simp [downWeight,h,card_insert_of_notMem hi,pow_succ,mul_comm]

private theorem down_mass_insert [DecidableEq V] {i : V} {W : Finset V}
    (hi : i ∉ W) (t : ℝ) (P : Finset V → Prop) :
    downMass t P (insert i W) =
      downMass t P W + t * downMass t (fun S => P (insert i S)) W := by
  unfold downMass
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  exact sum_congr rfl fun _ hY => down_weight_insert (fun h => hi (mem_powerset.mp hY h)) t P

private theorem down_moment_insert [DecidableEq V] {i : V} {W : Finset V}
    (hi : i ∉ W) (t : ℝ) (P : Finset V → Prop) :
    downMoment t P (insert i W) = downMoment t P W +
      t * (downMoment t (fun S => P (insert i S)) W +
        downMass t (fun S => P (insert i S)) W) := by
  unfold downMoment downMass
  rw [sum_powerset_insert hi]
  congr 1
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro Y hY
  have hy : i ∉ Y := fun h => hi (mem_powerset.mp hY h)
  rw [down_weight_insert hy, card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one]
  ring

/-- The coefficient c is characterized without division so the statement
also applies at zero fugacity. The family may be empty. -/
theorem downset_entropy {t c : ℝ} (ht : 0 ≤ t) (hc : c*t = (1+t)*Real.log (1+t))
    (P : Finset V → Prop) (hP : ∀ Y S, P Y → S ⊆ Y → P S) (W : Finset V) :
    c * downMoment t P W ≤ downMass t P W * Real.log (downMass t P W) := by
  induction W using Finset.induction_on generalizing P with
  | empty =>
    by_cases hp : P ∅ <;> simp [downMoment,downMass,downWeight,hp]
  | @insert i W hi ih =>
    let Q := fun S : Finset V => P (insert i S)
    have hQ : ∀ Y S, Q Y → S ⊆ Y → Q S :=
      fun Y S h hs => hP _ _ h (insert_subset_insert i hs)
    have hB : 0 ≤ downMass t Q W := sum_nonneg fun Y _ => down_nonneg ht Q Y
    have hBA : downMass t Q W ≤ downMass t P W := by
      apply sum_le_sum
      intro Y _
      by_cases h : Q Y
      · have hp := hP _ Y h (subset_insert i Y)
        simp [downWeight,h,hp]
      · simpa only [downWeight, if_neg h] using down_nonneg ht P Y
    rw [down_moment_insert hi, down_mass_insert hi]
    change c * (downMoment t P W + t * (downMoment t Q W + downMass t Q W)) ≤ _
    calc
      _ = c * downMoment t P W + t * (c * downMoment t Q W) +
          (1+t) * Real.log (1+t) * downMass t Q W := by rw [← hc]; ring
      _ ≤ _ := (add_le_add (add_le_add (ih P hP)
        (mul_le_mul_of_nonneg_left (ih Q hQ) ht)) le_rfl).trans (entropy_step hB hBA ht)

variable [Fintype V] {p : ℝ} {B : Graph V}

/-- The partition function bound is valid even for graphs containing
the empty edge. In that case both sides vanish. -/
theorem Z_entropy_all (B : Graph V) (hp : 0 < p) (hp' : p < 1/2) :
    (Real.log (1 + p / (1-p)) / p) * (∑ Y, bWeight p B Y * (Y.card : ℝ)) ≤
      Z p B * Real.log (Z p B) := by
  have h : 0 < 1-p := by linarith
  have hc : Real.log (1 + p / (1-p)) / p * (p / (1-p)) =
      (1 + p / (1-p)) * Real.log (1 + p / (1-p)) := by
    field_simp
    ring
  have hmain := downset_entropy (by positivity : 0 ≤ p / (1-p)) hc (Legal B)
    (fun _ _ h hs => h.mono hs) univ
  simpa only [downMoment,downMass,powerset_univ,downWeight,bWeight,Z] using hmain

theorem Z_entropy (hp : 0 < p) (hp' : p < 1/2) (_hB : ∅ ∉ B) :
    (Real.log (1 + p / (1-p)) / p) * (∑ Y, bWeight p B Y * (Y.card : ℝ)) ≤
      Z p B * Real.log (Z p B) :=
  Z_entropy_all B hp hp'

end Flagship.Containers
