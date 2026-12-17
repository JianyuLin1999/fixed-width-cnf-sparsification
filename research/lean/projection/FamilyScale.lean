import PhysicalShape

/-!
# Size bounds for hard uniform input families
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

open Robust.Cube
variable {t n D : ℕ} {ρ : ℝ}

def incidenceCount (k t w : ℕ) :=
  t * Fintype.card (labels k (k-1) w) * Fintype.card (labels k 1 w)

structure Tuning (k t w : ℕ) (ρ : ℝ) (D : ℕ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1/100
  many : 1 ≤ t
  large : 4096 ≤ ρ^3*w
  ratio : 1 ≤ ρ*D
  economy : 128*(2*k*step k) ≤ ρ^2*D
  separation : Real.log (2*D)+1 ≤ ρ*Real.log t

theorem large_counts (hk : 2 ≤ k) (t w : ℕ) :
    t*widthUnit k w^k ≤ 4^k * incidenceCount k t w := by
  have hd : 1 ≤ dim k w := Mixing.dim_pos (r:=k) (q:=w) le_rfl
  have ha := Nat.mul_le_mul (cores_ge (k-1) k hd) (cores_ge 1 k hd)
  rw [← pow_add,Nat.sub_add_cancel (by omega : 1 ≤ k)] at ha
  rw [show 4^k = 4^(k-1)*4^1 by rw [← pow_add,Nat.sub_add_cancel (by omega : 1 ≤ k)],
    incidenceCount,widthUnit]
  exact (Nat.mul_le_mul_left t ha).trans (le_of_eq (by unfold labels; ring))

theorem small_counts (hk : 2 ≤ k) (t w : ℕ) :
    incidenceCount k t w ≤ t*widthUnit k w^k := by
  have ha := Nat.mul_le_mul (cores_le (k-1) (dim k w) k) (cores_le 1 (dim k w) k)
  rw [← pow_add,Nat.sub_add_cancel (by omega : 1 ≤ k)] at ha
  rw [incidenceCount,mul_assoc]
  exact Nat.mul_le_mul_left _ ha

theorem regime (h : Tuning k t w ρ D) (h₁ : Shape (k-1) (dim k w) w k)
    (h₂ : Shape 1 (dim k w) w k) :
    Regime ρ t w (size (labels k (k-1) w)) (size (labels k 1 w)) D := by
  have hw := h₁.slots
  refine ⟨h.pos,h.small,by exact_mod_cast h.many,by exact_mod_cast (by omega : 0 < w),h.large,
    ?_,?_,h.ratio,?_,h.separation⟩
  · rw [size]; exact_mod_cast h₁.enough
  · rw [size]; exact_mod_cast h₂.enough
  linarith only [label_bits h₁,mul_le_mul_of_nonneg_right h.economy (Nat.cast_nonneg (α:=ℝ) w)]

theorem cell_bound (hk : 2 ≤ k) (hw : 5 ≤ w) (t : ℕ) :
    Fintype.card (Joint (Fin t) (cell k (k-1) w) (cell k 1 w)) ≤ (k+2)*t*widthUnit k w := by
  have h₁ : Shape (k-1) (dim k w) w k := ⟨by omega,by omega,hw,le_rfl⟩
  have h₂ : Shape 1 (dim k w) w k := ⟨by omega,by omega,hw,le_rfl⟩
  unfold Joint
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,← mul_add]
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add h₁.visible h₂.visible)).trans ?_
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),widthUnit]
  exact le_of_eq (by ring)

/-- The same family works at every admissible accuracy and cap multiplier. -/
theorem physical (hk : 2 ≤ k) (hw : 5 ≤ w) (ht : 1 ≤ t)
    (hn : (k+2)*t*widthUnit k w + k ≤ n) :
    ∃ F, ∀ (ρ : ℝ) (D : ℕ), Tuning k t w ρ D →
      Family (n:=n) k F t w (incidenceCount k t w) ρ := by
  have h₁ : Shape (k-1) (dim k w) w k := ⟨by omega,by omega,hw,le_rfl⟩
  have h₂ : Shape 1 (dim k w) w k := ⟨by omega,by omega,hw,le_rfl⟩
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  let : Nonempty (labels k (k-1) w) := h₁.inhabited
  let : Nonempty (labels k 1 w) := h₂.inhabited
  obtain ⟨F,hF⟩ := wired (w:=w) (Fin t) (by omega : 0 < k) (by omega : k-1+1=k)
    h₁.block h₂.block (h₁.wires hk) (h₂.wires hk) ((Nat.add_le_add_right (cell_bound hk hw t) k).trans hn)
  refine ⟨F,fun ρ D h => ?_⟩
  have he := regime h h₁ h₂
  have hi : size (Fin t) = t := by simp [size]
  rw [← hi] at he
  simpa only [hi,incidenceCount,Nat.cast_mul,size,Fintype.card_fin,labels] using hF ρ D he

end
end Robust.Design
