import ClockTransfer
import ClockSingleton

/-!
# Remaining time and the price of long and singleton tests
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

open Erasure (Frontier records target factor_absorb boundary)

structure Left (P p d : V → ℝ) (η : ℝ) (l : Finset V → ℝ) (n : ℕ) : Prop where
  span : ∀ i, Erasure.Span (P i) (p i) (d i) n
  pins : ∀ i, (5/8-3*η/16)*l {i} ≤ 3*(p i-n*expose d i)/4-P i/8

theorem Room.at_vertex (ht : Room P p) (i : V) : Erasure.Room (P i) (p i) :=
  ⟨ht.pos i,ht.small i,ht.lo i,ht.hi i⟩

theorem Left.step (h : Left P p d η l (n+1)) (ht : Room P p) (hd : 0 ≺ d) :
    (∀ i, expose d i ≤ P i / 4) ∧ Split p (expose d) (remProb p (expose d)) ∧
      Room P (remProb p (expose d)) ∧ Left P (remProb p (expose d)) d η l n := by
  have hh (i : V) := (h.span i).step (ht.at_vertex i) (hd i)
  have hs := Split.rem ht.lt (expose_pos hd) (fun i => (hh i).2.1.gap)
  refine ⟨fun i => (hh i).1,hs,⟨ht.pos,ht.small,fun i => (hh i).2.2.1.lo,
    fun i => (hh i).2.2.1.hi⟩,⟨fun i => (hh i).2.2.2,?_⟩⟩
  intro i
  have hl := h.pins i
  rw [Nat.cast_succ] at hl
  have h₁ := (hs.coord i).total
  have h₂ := mul_pos (hs.coord i).fst (hs.coord i).snd
  linarith only [hl,h₁,h₂]

variable [DecidableEq V]

theorem long_charge (ht : Chosen W P p K f) (hg : Frontier W K G (2*k))
    (hl : Charges P d η l) (hk : 0 < k) (ha : expose d ≺ p)
    (hu : ∀ i, expose d i ≤ P i/4) :
    ex W (expose d) (red W p (expose d) f) (fun X => ∑ F ∈ big G (2*k) X, l F) ≤
      η / 2^(k+2) * action W P p K f := by
  have hm := expose_pos hl.pos
  have hb := shrunk_lt hm
  have hh := ht.prob.red (shrunk_pos hm) (hb.trans ha)
  have h₁ := (source_sum ht hg hm ha hl.nn).trans
    (sum_le_sum (fun _ hd => record_transfer ht hg hl ha hk hd))
  rw [←mul_sum] at h₁
  have hx := hl.rate
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (target_sum hg ht.ideal hh ht.times.pos.le) (by positivity))
  have h₃ := ht.toTrial.boundary_le (shrunk_pos hm) (fun i => (hb i).le.trans (hu i))
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ η / (2:ℝ)^(5*(2*k)) * 2^(2*k) by positivity)
  refine h₂.trans (le_trans ?_ (factor_absorb hk hx ht.toTrial.nn))
  linarith only [h₄]

/-- A lower bound for every nonempty-test cover, with arbitrary test charges. -/
def Lower (l : Finset V → ℝ) (x : ℝ) (H : Graph V) :=
  ∀ G, Covers G H → x ≤ ∑ F ∈ G, l F

theorem lower_next (hg : Covers G H) (hx : Legal G X) (hh : Lower l x H) (hl : ∀ F, 0 ≤ l F) :
    Lower l (x-∑ F ∈ big G k X, l F) (small G k X) := by
  intro U hu
  have ht := hh _ (Erasure.through_cover hg (reach hx hu))
  have hs : ∑ F ∈ big G k X ∪ U, l F ≤ (∑ F ∈ big G k X, l F) + ∑ F ∈ U, l F := by
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun F _ => hl F)
  linarith

theorem lower_pins (ht : Trial W P p K f) (hr : ranked H W 1)
    (hh : ∀ X ∈ K, Legal H X) (hc : Charges P d η l)
    (hu : Left P p d η l 0) (hx : Lower l x H) :
    (5/8-3*η/16)*x ≤ action W P p K f := by
  let S := boundary W K ∅
  have hv := hx H (own_cover (fun E he => (hr E he).1))
  have hb : x ≤ ∑ i ∈ S, l {i} := by
    refine hv.trans ((sum_le_sum_of_subset_of_nonneg (Erasure.singletons hr hh)
      (fun _ _ _ => hc.nn _)).trans_eq ?_)
    exact sum_image (fun _ _ _ _ e => singleton_injective e)
  have he : 0 ≤ 5/8-3*η/16 := by linarith [hc.small]
  refine (mul_le_mul_of_nonneg_left hb he).trans (le_trans ?_ ht.forced)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by simpa using hu.pins i

end
end Flagship.Containers.Routing.Vertex
