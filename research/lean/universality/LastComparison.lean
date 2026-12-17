import LastEarly

/-!
# Finite comparison for the nondivisible subsequence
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}

def cut (n Δ s : ℕ) (p : ℝ) :=
  coin (pairs n) p fun G => mark (isolatedCount Δ G ≤ s)

theorem cut_more (hp : 0 ≤ p) (hu : p ≤ u) (hv : u ≤ 1) (n Δ s : ℕ) :
    cut n Δ s p ≤ cut n Δ s u := by
  let f := fun G : Host n => mark (isolatedCount Δ G ≤ s)
  have hf : Antitone (fun G => (-1:ℝ)*f G) := by
    intro G H h
    exact mul_le_mul_of_nonpos_left (mark_order fun h' => (count_anti h Δ).trans h') (by norm_num)
  have hh := coin_decreasing hp hu hv hf (pairs n)
  rw [coin_factor,coin_factor] at hh
  exact le_of_neg_le_neg (by simpa only [neg_one_mul,f,cut] using hh)

theorem mixed_rate (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 < s)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : Pin.Boost (n-s+1) (n-s) Δ (Pin.sizeAt (n-s) Δ) q) :
    failureRate n Δ s ≤ cut n Δ s (p+q-p*q) +
      (mismatches n Δ p q + trial n p (Twins.toll Δ s (fee Δ s n))) := by
  have h := mixed_order (W:=pairs n) hp hp' hq hu
    (c:=fun B A R => mark (failure Δ s (early (B ∪ A) R)))
    (h':=fun B A R => mark (isolatedCount Δ (B ∪ A) ≤ s) +
      (mark (mismatch Δ B A R) + mark (delayed Δ s B (early B R) A)))
    (fun B _ A _ R _ => routes Δ s B A R)
  rw [mixed_path _ _ _ (fun R => mark (failure Δ s R)),mixed_add,mixed_add,
    mixed_cut _ _ _ (fun X => mark (isolatedCount Δ X ≤ s))] at h
  exact h.trans (add_le_add_right (add_le_add_right (mixed_delay hp hp' hs hq hu hb) _) _)

theorem compare (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : p+q ≤ u) (hv : u ≤ 1)
    (ha : 0 ≤ a) (ht : q ≤ a*p) (hs : 0 < s)
    (hb : Pin.Boost (n-s+1) (n-s) Δ (Pin.sizeAt (n-s) Δ) q) :
    failureRate n Δ s ≤ cut n Δ s u +
      (a * (((Δ+1).choose 2:ℝ) * avgZ n Δ p) + avgZ n Δ p - avgZ n Δ u) +
      trial n p (Twins.toll Δ s (fee Δ s n)) := by
  have hp' : p ≤ 1 := by linarith
  have hq' : q ≤ 1 := by linarith
  obtain ⟨hl,h₁,h₂,h₃⟩ := OrderLaw.combine hp hp' hq hq'
  have H := mixed_rate hp hp' hs hq hq' hb
  have ht' := track_bound hp hp' hq hq' ha ht n Δ
  have hx := cut_more hl (h₂.trans hu) hv n Δ s
  have hy := avgZ_anti hl (h₂.trans hu) hv n Δ
  have hz := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (avgZ_anti hp h₁ h₃ n Δ) (Nat.cast_nonneg ((Δ+1).choose 2) (α:=ℝ))) ha
  linarith only [H,ht',hx,hy,hz]

end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
