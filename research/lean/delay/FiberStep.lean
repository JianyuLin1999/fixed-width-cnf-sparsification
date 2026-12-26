import FiberRoom
import FiberLoss

/-!
# A two-price recursion with a common outer downset
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem step (hr : ranked H (A ∪ B) r) (hd : Disjoint B A) (hk : IdealOn B K)
    (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hp : p < 1)
    (hη : 0 < η) (hu : η ≤ 1/2) (hm : (m:ℝ)*η^7 = 1)
    (hl : η^4*p ≤ y) (hpy : y ≤ p)
    (hf : ∀ Y ∈ K, exp (-M) ≤ chance A p H Y) (hT : 0 ≤ T)
    (hc : Vertex.Lower (tagCost A q (η^6*q)) T H) :
    (5/8 - 3*η/8)*y*(T/(η^6*q)) + 2*loss B K (y/8) + 2*loss B K (y/16) ≤
      loss B K y + m*M := by
  have hp₀ := (mul_pos (Erasure.scale_pos r) hq).trans_le hh
  have hy := lt_of_lt_of_le (by positivity : 0 < η^4*p) hl
  have ht := full_room A hp₀ hp hy hpy
  have hv := (Vertex.initial_trial ht (safe_ideal hk hr m)).1
  have hw : Vertex.Lower (fee A q y η) (y/(η^6*q)*T) (pile A m H) :=
    pile_lower hm (by positivity) hq.le (by positivity) hc
  have he := action_price (pile_rank hr m) (fees A hq hη (by linarith) hy hpy)
    (remaining A hq hh hp hη hu hl hy hpy) (by positivity : 0 ≤ y/(η^6*q)*T) hw hv
    (fun _ h => (mem_filter.mp h).2)
  have he' := he.trans (bill_upper hd hk hr ht hy (hpy.trans_lt hp) hf m)
  simp only [div_eq_mul_inv] at he' ⊢
  linarith only [he']

theorem recurse {D : ℝ → ℝ}
    (hp : 0 < p) (hη : 0 < η) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hn : ∀ y, 0 < y → y ≤ p → 0 ≤ D y)
    (hs : ∀ y, η^4*p ≤ y → y ≤ p →
      (5/8-3*η/8)*y*x + 2*D (y/8) + 2*D (y/16) ≤ D y + a)
    (n : ℕ) (hl : η^4*p*16^n ≤ y) (hy : y ≤ p) :
    (1-η-(1/2)^n)*y*x ≤ D y + (4^n-1)*a := by
  have hy' := lt_of_lt_of_le (by positivity : 0 < η^4*p*16^n) hl
  induction n generalizing y with
  | zero =>
    rw [pow_zero,pow_zero]
    linarith only [hn y hy' hy,mul_nonneg (mul_pos hη hy').le hx]
  | succ n ih =>
    rw [pow_succ _ n] at hl
    have h₀ := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n:=n))
      (by positivity : 0 ≤ η^4*p)
    have he := hs y (by linarith) hy
    have hb := ih (y:=y/16) (by linarith) (by linarith) (by positivity)
    have hc := ih (y:=y/8) (by linarith) (by linarith) (by positivity)
    rw [pow_succ,pow_succ]
    linarith only [ha,he,hb,hc,mul_nonneg (mul_pos hη hy').le hx,
      show 0 ≤ (1/2)^n*y*x by positivity]

end
end Flagship.Containers.Routing.Fibers
