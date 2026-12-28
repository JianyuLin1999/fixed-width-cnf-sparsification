import TraceRareLevel

/-!
# Trace sums under a bound on the multiplicity of omissions
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q : Finset I} {i j : I} {r q m : ℕ}

/-- Combine the ordinary per-label estimate with one exceptional class.
The stronger budget for an exceptional pair saves one more label. -/
private theorem rare_sum {S : Finset (Finset I)} (E : Finset I)
    (c : Finset I → ℕ) {C : ℕ} (h₃ : 3 ≤ q)
    (hn : (∑ P ∈ S, P.card) ≤ 2^q + 3)
    (ha : ∀ P ∈ S, (1 < P.card → P ≠ E) → 2^(q+1) * c P ≤ P.card * C)
    (hb : E ∈ S → 1 < E.card → 2 * c E ≤ C ∧ (E.card = 2 → 4 * c E ≤ C)) :
    ∑ P ∈ S, c P ≤ C := by
  apply Nat.le_of_mul_le_mul_left (c:=2^(q+1)) _ (by positivity)
  by_cases he : E ∈ S ∧ 1 < E.card
  · obtain ⟨he,hsize⟩ := he
    obtain ⟨h₁,h₂⟩ := hb he hsize
    have hx : 2^(q+1) * c E + 3*C ≤ 2^q*C + E.card*C := by
      rw [pow_succ]
      by_cases h : E.card = 2
      · have hd := Nat.mul_le_mul_left (2^q) (h₂ h)
        have hu := Nat.mul_le_mul_right C (Nat.pow_le_pow_right (n:=2) (by decide) h₃)
        rw [h]
        linarith only [hd,hu]
      have hd := Nat.mul_le_mul_left (2^q) h₁
      have hu := Nat.mul_le_mul_right C (show 3 ≤ E.card by omega)
      linarith only [hd,hu]
    have ht : 2^(q+1) * ∑ P ∈ S.erase E, c P ≤ (∑ P ∈ S.erase E, P.card) * C := by
      rw [mul_sum,sum_mul]
      exact sum_le_sum fun P hp => ha P (mem_erase.mp hp).2 fun _ => (mem_erase.mp hp).1
    rw [← add_sum_erase S card he] at hn
    rw [← add_sum_erase S c he,mul_add]
    have hh := Nat.mul_le_mul_right C hn
    rw [pow_succ] at hx ht ⊢
    linarith only [hx,ht,hh]
  rw [mul_sum]
  refine (sum_le_sum fun P hp => ha P hp (fun h he' => he ⟨he' ▸ hp,he' ▸ h⟩)).trans ?_
  rw [←sum_mul]
  refine Nat.mul_le_mul_right C (hn.trans ?_)
  have := Nat.pow_le_pow_right (n:=2) (by decide) h₃
  rw [pow_succ]
  omega

/-- The trace estimate at every reference when q can be chosen with
3 ≤ q ≤ n/r and n ≤ 2^q + 3. No focused-family hypothesis is needed. -/
theorem rareRows.tally (h : rareRows W f J r)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hr' : 0 < r) (h₃ : 3 ≤ q) (hq : q * r ≤ J.card) (hn : J.card ≤ 2^q + 3) :
    (∑ P ∈ traceParts W f J i, 2^⌊left W w f T P⌋₊) ≤ (2 : ℕ)^⌊left W w f T J⌋₊ := by
  by_cases hh : rareRows W f J 2
  · exact hh.two hw hr hc hf ho hi
  have a := of_optima hw hr hc hf ho
  have hm := h.level a ho hr' hq hh
  exact rare_sum (emptyTrace W f J i) (fun P => 2^⌊left W w f T P⌋₊)
    h₃ ((traceParts_sum W f J i).le.trans hn) (fun _ => h.per_label a hw ho hi hr' hq hm)
    (h.exception a ho hi hr' hq hm h₃)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
