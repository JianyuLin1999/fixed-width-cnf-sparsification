import WalkZero

/-!
# Independence of functions supported on disjoint groups of rows
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
variable [Fintype V] {f g : (V → ℕ) → ℝ}

def localTo (S : Finset V) (f : (V → ℕ) → ℝ) : Prop :=
  ∀ b d, (∀ v ∈ S, b v = d v) → f b = f d

def counts (Z : Finset (V × Fin m)) (i : V) := (fibre Z i).card

def avg (m : ℕ) (f : (V → ℕ) → ℝ) :=
  law (univ : Finset (V × Fin m)) (log 2) fun Z => f (counts Z)

theorem avg_sub (m : ℕ) (f : (V → ℕ) → ℝ) :
    avg m (fun b => 1 - f b) = 1 - avg m f := by
  rw [avg,law_sub',law_const]
  rfl

theorem factorize (h : Disjoint W S) (hf : localTo W f) (hg : localTo S g)
    (m : ℕ) :
    avg m (fun b => f b * g b) = avg m f * avg m g := by
  let L := W ×ˢ (univ : Finset (Fin m))
  let R := univ \ L
  have eqn (Z : Finset (V × Fin m)) (hz : Z ⊆ L) (Y : Finset (V × Fin m)) (hy : Y ⊆ R) :
      f (counts (Z ∪ Y)) = f (counts Z) ∧ g (counts (Z ∪ Y)) = g (counts Y) := by
    constructor
    · refine hf _ _ fun v hv => congrArg card ?_
      ext i
      have h₁ : (v,i) ∉ Y := fun hi => (mem_sdiff.mp (hy hi)).2 (by simp [L,hv])
      simp [fibre,h₁]
    refine hg _ _ fun v hv => congrArg card ?_
    ext i
    have h₂ : (v,i) ∉ Z := fun hi => disjoint_left.mp h (mem_product.mp (hz hi)).1 hv
    simp [fibre,h₂]
  have hl : Disjoint L R := sdiff_disjoint.symm
  have hu : L ∪ R = univ := union_sdiff_of_subset (subset_univ L)
  unfold avg
  have hj := law_product hl (f:=fun Z => f (counts Z)) (g:=fun Y => g (counts Y))
    (h:=fun D => f (counts D) * g (counts D)) (fun Z hz Y hy => by
      rw [(eqn Z hz Y hy).1,(eqn Z hz Y hy).2]) (log 2)
  have hx := law_product hl (f:=fun Z => f (counts Z)) (g:=fun _ => 1)
    (h:=fun D => f (counts D)) (fun Z hz Y hy => by rw [(eqn Z hz Y hy).1,mul_one]) (log 2)
  have hy := law_product hl (f:=fun _ => 1) (g:=fun Y => g (counts Y))
    (h:=fun D => g (counts D)) (fun Z hz Y hy => by rw [(eqn Z hz Y hy).2,one_mul]) (log 2)
  rw [hu] at hj hx hy
  rw [law_const,mul_one] at hx
  rw [law_const,one_mul] at hy
  rw [hj,hx,hy]

end
end Flagship.Containers.Routing.Half.Walk
