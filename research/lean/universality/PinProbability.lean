import PinExpose

/-!
# Lower bound for every selected template, including edgeless templates
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

theorem many_likely {o : Fin n} (hp : 0 < p) (hp' : p ≤ 1)
    (hx : RootScale n K L 0 (multiplier K) l ω a)
    (hg : goodShape W C K ω p) (ho : o ∈ W) (hn : 2*K ≤ n)
    (hs : 𝒜 ⊆ above W.card {v}) (hc : (above W.card {v}).card ≤ 8*𝒜.card) :
    typical n p (exponentCap K) (fun G => rootedMean W C p / lowerScale K (multiplier K) <
      amount (pushGraph C) (selected W o v 𝒜) G) := by
  unfold typical
  by_cases h : C.Nonempty
  · have he := many_selected ho hg.1 hn hs hc C hp
    have hl := subset_low hp hp' hx.rising hx.mult hg h {v}
      (show selected W o v 𝒜 ⊆ places W o {v} univ from filter_subset ..)
      (by simpa using he) hx.thin hx.loss
    simp only [card_singleton,Nat.cast_one,mul_one,one_mul] at hl
    simp only [not_lt]
    refine hl.trans ?_
    have h₀ := hx.large
    have h₁ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [one_div,←Real.exp_log (by positivity : 0 < (n:ℝ)^(exponentCap K)),←Real.exp_neg,
      Real.exp_le_exp,neg_le_neg_iff,Real.log_pow]
    have h₂ := hx.union
    rw [Nat.cast_zero,mul_zero,add_zero] at h₂
    linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))]
  rw [not_nonempty_iff_eq_empty.mp h]
  have he (G : Host n) : rootedMean W ∅ p / lowerScale K (multiplier K) <
      amount (pushGraph (∅ : Host n)) (selected W o v 𝒜) G := by
    have hn' := Nat.zero_lt_of_lt o.isLt
    have hc' : 0 < multiplier K := multiplier_pos K
    have h₃ := many_selected ho hg.1 hn hs hc (∅ : Host n) hp
    rw [card_empty,pow_zero,one_mul] at h₃
    have h₄ : 0 < shapeMass W ∅ p := shapeMass_pos hn' hp W ∅
    unfold rootedMean lowerScale amount
    simp only [pushGraph,image_empty,empty_subset,mark_true trivial,
      sum_const,nsmul_eq_mul,mul_one]
    field_simp
    linarith
  simp only [he,not_true_eq_false,mark_false (by simp : ¬False),coin_fixed]
  positivity

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
