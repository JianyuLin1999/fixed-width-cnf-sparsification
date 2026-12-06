import SignedCylinder
import ExplicitGeometry
namespace ExplicitCNF.Signed
open Finset Phase9.LocalBarrier
open scoped Classical
variable {X F : Type*} [Fintype X] [Fintype F] [Field F] [DecidableEq X] [DecidableEq F]

theorem polynomial_cylinder {k} (x : X ↪ F) (ks : k≤Fintype.card X)
    (E : Finset (X × F)) (d : E.card≤k) :
    (cyl (univ.image (graph x (k:=k))) E).card ≤ (Fintype.card F)^(k-E.card) :=
  graph_cylinder_bound ks (graph x) (fun f c=>(poly f).eval (x c))
    (mem_graph x) (eq_of_common x) E d

noncomputable abbrev letters {k : ℕ} (x : X ↪ F) := univ.image (graph x (k:=k))

theorem sample_of_graphs {k : ℕ} (x : X ↪ F)
    (ks : k≤Fintype.card X) (hs : 2≤Fintype.card X) (hk : 0<k)
    (powle : (Fintype.card X)^k≤Fintype.card F)
    (R : Finset (Finset (X×F))) (sub : R⊆ letters (k:=k) x)
    (kept : (letters (k:=k) x).card ≤ 3*R.card) (a : ℝ) (a0 : 0≤a)
    (miss : ∀ K : Finset (Finset (X×F)), (∀ P∈K,P.card≤k-1) →
      (level (V:=X×F) k).card ≤ 24*((level k).filter (fun e => ¬avoids K e)).card →
      (((letters (k:=k) x).filter (avoids K)).card:ℝ)*Fintype.card X ≤ a*(letters (k:=k) x).card) :
    ExactWidth.Prefix.Sample k R (3*(a+2*k)/Fintype.card X) := by
  classical
  apply sample_of_counts (Fintype.card_prod X F) hs hk powle sub _ kept a0
    (polynomial_cylinder x ks) miss
  unfold letters
  rw [card_image_of_injective _ (graph_inj x ks)]
  simp
#print axioms sample_of_graphs
end ExplicitCNF.Signed
