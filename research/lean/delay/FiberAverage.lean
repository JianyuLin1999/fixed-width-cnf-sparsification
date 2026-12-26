import ClockRank

/-!
# Independent samples on disjoint blocks and relabelled coordinates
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

theorem join_avg (hd : Disjoint A B) (a : V → ℝ) (f : Finset V → ℝ) :
    Vertex.avg (A ∪ B) a f = Vertex.avg A a (fun X => Vertex.avg B a (fun Y => f (X ∪ Y))) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union,Vertex.avg_insert (by simp [hi,hd.1]),Vertex.avg_insert hi,ih hd.2,ih hd.2]
    simp only [insert_union]

theorem embed_avg [DecidableEq I] (e : V ↪ I) (a : I → ℝ) (b : V → ℝ)
    (he : ∀ i ∈ W, a (e i) = b i) (g : Finset I → ℝ) :
    Vertex.avg (W.image e) a g = Vertex.avg W b (fun X => g (X.image e)) := by
  induction W using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i W hi ih =>
    have hm : e i ∉ W.image e := by simpa using hi
    have hw (v) (hv : v ∈ W) := he v (mem_insert_of_mem hv)
    rw [image_insert,Vertex.avg_insert hm,Vertex.avg_insert hi,he i (mem_insert_self _ _),
        ih hw,ih hw]
    simp only [image_insert]

theorem scalar (W : Finset V) (p : ℝ) (f : Finset V → ℝ) :
    Vertex.avg W (Vertex.ray p) f = coin W p f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin]
  | @insert i W hi ih => rw [Vertex.avg_insert hi,coin_insert hi,ray_apply,ih,ih]

end
end Flagship.Containers.Routing.Fibers
