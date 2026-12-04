import GridFamily
import OrderCertificates
import PrefixWords
import CoverRate
import Mathlib.Data.Nat.Sqrt

/-! Quantitative lower bound on same-variable, bounded-literal-occurrence
    covers of width-three formulas, allowing overlapping outputs. -/
namespace Phase3.GridSparsification
open GridFamily BlockOptions Filter

/-- Only the centre literal of each block has to obey the limit in this finite bound. -/
theorem grid_outputs {t h D M : ℕ} (hh : 2*D ≤ h*h) (hp : 0 < h)
    (m : Fin M → ℕ) (F : (o : Fin M) → CNF t h (m o))
    (covers : ∀ v, grid v ↔ ∃ o, models (F o) v)
    (centres : ∀ o i, (centreClauses (F o) i).card ≤ D)
    (width : ∀ o q, (F o q).card ≤ 3) : (18/17:ℝ)^t ≤ M := by
  classical
  have : Nonempty (Label h) := ⟨.inl (⟨0,hp⟩,⟨0,hp⟩)⟩
  let Q := (Fintype.card (Label h):ℝ)
  have qpos : 0 < Q := by dsimp only [Q]; exact_mod_cast Fintype.card_pos (α:=Label h)
  apply CoverRate.outputs (fun o => words (F o))
  · intro w
    obtain ⟨o,ok⟩ := (covers _).mp (decodeWord_legal w)
    exact ⟨o, mem_words.mpr ok⟩
  · intro o
    apply PrefixWords.count_of_options _ ((17/18:ℝ)*Q) (by positivity)
    intro w hw i
    have sound v (hv : models (F o) v) := (covers v).mpr ⟨o,hv⟩
    obtain ⟨miss,cert⟩ := output_conditions (F o) sound (centres o) (width o) hh w hw i
    apply (OrderCertificates.sum_options _ w i (by decide : 0 < 3) cert).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change Q ≤ 6 * _ at miss
    change Q - _/3 ≤ (17/18)*Q
    linarith only [miss]

/-- A same-variable cover of the models of an input formula. Output clauses may
    mix variables from arbitrary blocks, and models may occur in several outputs. -/
def HasCover {t h m : ℕ} (input : CNF t h m) (D M : ℕ) : Prop :=
  ∃ (counts : Fin M → ℕ) (F : (o : Fin M) → CNF t h (counts o)),
    (∀ v, models input v ↔ ∃ o, models (F o) v) ∧ (∀ o q, (F o q).card ≤ 3) ∧
    ∀ o (lit : Variable t h × Bool), (Finset.univ.filter (fun q => lit ∈ F o q)).card ≤ D

/-- The output allowance is a polynomial in n times 2^(ε n), where n=(1+2h)t.
    Even the polynomial and its degree can depend on h. -/
def SparsifiesAt (D : ℕ) (ε : ℝ) : Prop :=
  ∀ h : ℕ, 0 < h → ∃ (C : ℝ) (p : ℕ), 0 < C ∧
    ∀ᶠ t : ℕ in atTop, ∀ (m : ℕ) (F : CNF t h m), (∀ q, (F q).card ≤ 3) →
      ∃ M : ℕ, HasCover F D M ∧
        (M:ℝ) ≤ C * (1+(1+2*(h:ℝ))*t)^p * ((2:ℝ)^(ε*(1+2*(h:ℝ))))^t

/-- Even with an arbitrary polynomial factor, the actual grid input forces
    ε times its variables per block to exceed the stated absolute constant. -/
theorem rate {h D : ℕ} {ε : ℝ} (hp : 0 < h) (hh : 2*D ≤ h*h) (hyp : SparsifiesAt D ε) :
    Real.logb 2 (18/17) ≤ ε*(1+2*(h:ℝ)) := by
  obtain ⟨C,p,hC,inputs⟩ := hyp h hp
  let v : ℝ := 1+2*(h:ℝ)
  have v0 : 0 ≤ v := by dsimp [v]; positivity
  let b : ℝ := (2:ℝ)^(ε*v)
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  apply CoverRate.epsilon
  apply CoverRate.exponential_rate (a:=18/17) (b:=b) (C:=C*(1+v)^p) p (by norm_num) hb.le (by positivity)
  filter_upwards [inputs, eventually_ge_atTop (1:ℕ)] with t all ht
  obtain ⟨M, ⟨counts,F,covers,width,deg⟩, bound⟩ := all _ (GridFamily.input t h) (fun q => (GridFamily.input_width t h q).le)
  have union v' := (GridFamily.models_input v').symm.trans (covers v')
  have low := grid_outputs hh hp counts F union (fun o i => deg o ((i,none),false)) width
  have tr : (1:ℝ) ≤ t := by exact_mod_cast ht
  have poly : 1+v*t ≤ (1+v)*t := by linarith only [tr]
  have pow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+v*(t:ℝ)) poly p
  change (M:ℝ) ≤ C*(1+v*t)^p*b^t at bound
  calc
    (18/17:ℝ)^t ≤ _ := low.trans bound
    _ ≤ C*((1+v)*t)^p*b^t := by gcongr
    _ = (C*(1+v)^p)*((t:ℝ)^p*b^t) := by rw [mul_pow]; ring

/-- Explicit reciprocal-square obstruction. The positive part handles large ε. -/
theorem quadratic_lower {D : ℕ} {ε : ℝ} (he : 0 < ε) (hyp : SparsifiesAt D ε) :
    (max 0 (Real.logb 2 (18/17)/ε - 3))^2/8 ≤ (D:ℝ) := by
  let h := Nat.sqrt (2*D)+1
  have room : 2*D ≤ h*h := (Nat.lt_succ_sqrt _).le
  have root : (Nat.sqrt (2*D):ℝ) ≤ Real.sqrt (2*D) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' (2*D)
  have hi : (h:ℝ) ≤ Real.sqrt (2*D)+1 := by dsimp [h]; push_cast; linarith
  exact CoverRate.quadratic he hi (rate (by dsimp [h]; omega) room hyp)

/-- A positive absolute constant in the reciprocal-square lower bound, at
    every sufficiently small positive ε. -/
theorem reciprocal_square {D : ℕ} {ε : ℝ} (he : 0 < ε)
    (small : ε ≤ Real.logb 2 (18/17)/6) (hyp : SparsifiesAt D ε) :
    (Real.logb 2 (18/17))^2 / 32 ≤ (D:ℝ)*ε^2 := by
  let c := Real.logb 2 (18/17)
  change ε ≤ c/6 at small
  have h := quadratic_lower he hyp
  change (max 0 (c/ε - 3))^2/8 ≤ (D:ℝ) at h
  have lower : c/(2*ε) ≤ c/ε-3 := by
    field_simp
    nlinarith only [small]
  have left : 0 ≤ c/(2*ε) := by
    have hc : 0 ≤ c := by linarith
    positivity
  have sq := pow_le_pow_left₀ left (lower.trans (le_max_right 0 (c/ε-3))) 2
  rw [div_pow] at sq
  have den : 0 < (2*ε)^2 := by positivity
  have cleared := (div_le_iff₀ den).mp sq
  have both := mul_le_mul_of_nonneg_right (show (max 0 (c/ε-3))^2 ≤ 8*(D:ℝ) by linarith) den.le
  change c^2/32 ≤ (D:ℝ)*ε^2
  nlinarith only [cleared.trans both]

end Phase3.GridSparsification
