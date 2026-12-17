import MoonMoser

/-!
# Resampling one independent vertex color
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
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


abbrev Coloring (n k : ℕ) := Fin n → Fin k

def tradeColor (v : Fin n) (p : Coloring n k × Fin k) :=
  (update p.1 v p.2,p.1 v)

theorem trade_involutive (v : Fin n) : Involutive (tradeColor (k:=k) v) := by
  rintro ⟨g,x⟩
  simp [tradeColor]

theorem resample (hk : 0 < k) (v : Fin n) (p : Coloring n k → ℝ) :
    avg univ p = avg univ (fun g => avg univ fun x => p (update g v x)) := by
  let τ : Coloring n k × Fin k ≃ Coloring n k × Fin k :=
    ⟨tradeColor v,tradeColor v,trade_involutive v,trade_involutive v⟩
  have he := τ.sum_comp (fun a => p a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change ∑ g : Coloring n k, ∑ x : Fin k, p (update g v x) =
      ∑ g : Coloring n k, ∑ _x : Fin k, p g at he
  simp only [avg,←sum_div,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem resample_avg (hk : 0 < k) (v : Fin n) (p g : Coloring n k → ℝ)
    (he : ∀ C, (avg univ fun x => p (update C v x)) = g C) :
    avg univ p = avg univ g :=
  (resample hk v p).trans (avg_congr (fun _ _ => he _))

def rainbow (f : Coloring n k) (X : Point n) := Set.InjOn f (X : Set (Fin n))

theorem rainbow_more (hv : v ∉ X) (f : Coloring n k) (x : Fin k) :
    rainbow (update f v x) (insert v X) ↔ rainbow f X ∧ x ∉ X.image f := by
  have he (w) (hw : w ∈ X) : update f v x w = f w :=
    update_of_ne (by rintro rfl;exact hv hw) _ _
  constructor
  · intro h
    refine ⟨fun u hu w hw h' => h (mem_insert_of_mem hu) (mem_insert_of_mem hw)
      ((he u hu).trans (h'.trans (he w hw).symm)),?_⟩
    rintro hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    have hh := h (mem_insert_of_mem hw) (mem_insert_self v X) ((he _ hw).trans
      (update_self v (f w) f).symm)
    exact hv (hh ▸ hw)
  rintro ⟨h,hx⟩ u hu' w hw' h'
  rcases mem_insert.mp hu' with rfl|hu <;> rcases mem_insert.mp hw' with rfl|hw
  · rfl
  · rw [update_self,he w hw] at h'
    exact False.elim (hx (mem_image.mpr ⟨w,hw,h'.symm⟩))
  · rw [update_self,he u hu] at h'
    exact False.elim (hx (mem_image.mpr ⟨u,hu,h'⟩))
  rw [he u hu,he w hw] at h'
  exact h hu hw h'

end
end Typical.Survival
