import FiberLegality
import FiberAverage

/-!
# Conditional independence of all copied blocks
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

def chance (A : Finset V) (p : ℝ) (H : Graph V) (Y : Finset V) :=
  Vertex.avg A (Vertex.ray p) (fun X => okay H (X ∪ Y))

theorem repeated (hd : Disjoint B A) (hy : Y ⊆ B)
    (p y : ℝ) (H : Graph V) (m : ℕ) :
    Vertex.avg (page A m) (rate A p y)
      (fun D => okay (pile A m H) (Y.image (band 0) ∪ D)) =
      chance A p H Y ^ m := by
  induction m with
  | zero => simp [page,pile,okay,Legal]
  | succ m ih =>
    have he (i) (hi : i ∈ A) : rate A p y (band m i) = Vertex.ray p i := by
      simp [rate,split,hi]
    rw [page_succ,join_avg (band_page A m),embed_avg _ _ _ he,pow_succ,←ih]
    rw [mul_comm]
    unfold chance
    rw [←Vertex.avg_mul]
    apply Vertex.avg_congr
    intro X hx
    rw [←Vertex.avg_scale]
    apply Vertex.avg_congr
    intro D hs
    simp only [okay,pile_succ hd hx hy hs]
    split_ifs <;> grind

theorem read_avg (hd : Disjoint B A) (p y : ℝ) (m : ℕ)
    (g : Finset (V × ℕ) → ℝ) :
    Vertex.avg (book A B m) (rate A p y) g =
      Vertex.avg B (Vertex.ray y) (fun Y =>
        Vertex.avg (page A m) (rate A p y) (fun D => g (Y.image (band 0) ∪ D))) := by
  have he (i) (hi : i ∈ B) : rate A p y (band 0 i) = Vertex.ray y i := by
    simp [rate,split,disjoint_left.mp hd hi]
  rw [book,join_avg (spine_page hd m),embed_avg _ _ _ he]

end
end Flagship.Containers.Routing.Fibers
