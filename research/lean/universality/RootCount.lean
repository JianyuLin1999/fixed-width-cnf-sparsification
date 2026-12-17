import PivotPush
import PivotPhotos

/-!
# Bounding restrictions on the vertices of overlaps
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

def localized (W : Finset (Fin n)) (R : Finset (Fin n → Fin n)) :=
  ∀ f ∈ R, ∀ g ∈ R, (∀ v ∈ W, f v = g v) → f = g

theorem localized.sub (hr : localized W R) (hq : Q ⊆ R) : localized W Q :=
  fun f hf g hg => hr f (hq hf) g (hq hg)

theorem localized.eq_card (hr : localized W R) (o : Fin n) :
    (traces o W R).card = R.card := by
  refine card_image_of_injOn fun f hf g hg h => hr _ hf _ hg fun v hv => ?_
  exact (cut_at hv o f).symm.trans ((congrFun h _).trans (cut_at hv o g))

theorem region_bound (o : Fin n) (h : ∀ f ∈ R, ∀ v ∈ W, f v ∈ T) :
    (traces o W R).card ≤ T.card^W.card := by
  have hh : ∀ f ∈ traces o W R, ∀ v ∈ W, f v ∈ T := by
    intro g hg v hv
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    rw [cut_at hv];exact h f hf v hv
  let t := fun _ : Fin n => T
  rw [show T.card^W.card = (W.pi t).card by rw [card_pi];simp [t]]
  refine card_le_card_of_injOn (fun f v _ => f v) (fun f hf => mem_pi.mpr (hh f hf)) ?_
  intro f hf g hg he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hf
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hg
  refine cut_agree (fun v hv => ?_) _
  have hu : cutMap o W f v = cutMap o W g v := congrFun (congrFun he v) hv
  rwa [cut_at hv,cut_at hv] at hu

theorem localized.regions (hr : localized W R) (o : Fin n) (hs : S ⊆ W)
    (h : ∀ f ∈ R, ∀ v ∈ S, f v ∈ T) (ht : T.card ≤ M) (hk : W.card ≤ K) (hm : 0 < M) :
    R.card * n^S.card ≤ M^K * n^W.card := by
  have he := trace_union o S (W \ S) R
  rw [union_sdiff_of_subset hs,hr.eq_card] at he
  have hu := region_bound o (W:=W \ S) (T:=univ) (R:=R) (fun _ _ _ _ => mem_univ _)
  rw [card_univ,Fintype.card_fin] at hu
  have hx := (region_bound o h).trans ((Nat.pow_le_pow_left ht _).trans
    (Nat.pow_le_pow_right hm ((card_le_card hs).trans hk)))
  refine (Nat.mul_le_mul_right _ (he.trans (Nat.mul_le_mul hx hu))).trans ?_
  rw [mul_assoc,←pow_add,card_sdiff_add_card_eq_card hs]

end
end Flagship.Containers.Routing.Universality.Pivot
