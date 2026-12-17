import PolynomialError

/-!
# Transfer of one- and two-insertion tests to exact avoidance
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


theorem tip_guard {g : Point n → Fin n → ℝ} {p : Point n → ℝ}
    (hp : ∀ B ∈ A, 0 ≤ p B)
    (hg : ∀ B ∈ A, ∀ X ⊆ B, ∀ v ∈ B, |g X v| ≤ p B) :
    |tip A i g| ≤ avg A p := by
  apply (avg_abs _ _).trans
  refine avg_mono fun B hb => ?_
  apply (avg_abs _ _).trans
  refine avg_le (hp B hb) fun v hv => ?_
  apply (avg_abs _ _).trans
  exact avg_le (hp B hb) fun X hx => hg _ hb _
    ((mem_powersetCard.mp hx).1.trans (erase_subset _ _)) _ hv

theorem Faithful.follow (hf : Faithful A φ ψ e) (i : ℕ) :
    |follows A i φ φ - follows A i ψ ψ| ≤ e := by
  obtain ⟨p,hp,hl,hk⟩ := hf.controls
  rw [follows,follows,←tip_sub]
  exact (tip_guard hp fun B hb X hx v hv => hk B hb X hx _ (insert_subset hv hx)).trans hl

theorem Faithful.self (hf : Faithful A φ ψ e) (ha : Uniform A j) (hi : i < j) :
    |pairing A i φ φ - pairing A i ψ ψ| ≤ e := by
  obtain ⟨p,hp,hl,hk⟩ := hf.controls
  rw [pairing,pairing,←tip_before ha hi,←tip_before ha hi,←tip_sub]
  exact (tip_guard hp fun B hb X hx _ _ => hk B hb X hx X hx).trans hl

theorem Faithful.twin_error (hf : Faithful A φ ψ e) (i : ℕ) :
    |twin A i φ - twin A i ψ| ≤ e := by
  obtain ⟨p,hp,hl,hk⟩ := hf.controls
  rw [twin,twin,←tip_sub]
  refine le_trans (tip_guard hp ?_) hl
  intro B hb X hx v hv
  rw [←avg_mul,←avg_mul,←avg_sub]
  apply (avg_abs _ _).trans
  exact avg_le (hp B hb) fun u _ => hk B hb X hx _
    (insert_subset hv ((erase_subset u X).trans hx))

theorem val_chain (F : Finset (Point n)) (hs : X ⊆ Y) : val F X * val F Y = val F Y := by
  by_cases h : Free F Y
  · rw [val,flag_yes (h.mono hs),one_mul]
  rw [val,val,flag_no h,mul_zero]

theorem val_follows (ha : Uniform A j) (hi : i < j) (F : Finset (Point n)) :
    follows A i (val F) (val F) = law A (i+1) (val F) := by
  rw [follows,←tip_next ha hi]
  exact tip_congr ha hi fun X _ v _ => val_chain F (subset_insert _ _)

theorem val_self (A F : Finset (Point n)) (i : ℕ) :
    pairing A i (val F) (val F) = law A i (val F) := by
  rw [pairing]
  exact congrArg (law A i) (funext fun _ => val_chain _ Subset.rfl)

end
end Typical.Survival
