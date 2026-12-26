import SplitDouble
import SplitRigid

/-!
# A sharp leading coefficient is equivalent to exact equality at every positive time
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

open Dyad.Exact

theorem realized (h : Blocks w W H m) : Many H W w m := by
  induction h with
  | empty U =>
    refine ⟨fun _ => ∅,fun i j _ => ?_,fun i => ?_⟩
    · exact Fin.ext (by have h := i.isLt;have h' := j.isLt; simp only [pow_zero] at h h'; omega)
    refine ⟨empty_subset _,by simp,touches.mpr ?_⟩
    simp
  | @add U L R G m _ hs hf ha hb ih =>
    obtain ⟨f,hi,ho⟩ := ih
    obtain ⟨g,hj,hp⟩ := two_sides (w:=w) hs ha hb
    let e := (Fintype.equivFinOfCardEq
      (show Fintype.card (Bool × Fin (2^m)) = 2^(m+1) by simp [pow_succ,mul_comm])).symm
    refine ⟨fun i => g (e i).1 ∪ f (e i).2,?_,?_⟩
    · exact (combine_injective hj hi (fun i => (hp i).1) (fun j => (ho j).1) hf).comp e.injective
    intro i
    rw [Nat.cast_succ,add_comm (m:ℝ)]
    exact (hp _).combine (ho _) hf

theorem classify (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w m) :
    Many H W w m ↔ Blocks w W H m := ⟨Many.blocks hw hr hc,realized⟩

theorem exact_time (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w m)
    (ht : 0 < t) :
    Many H W w m ↔ survive H W w t = exp (-((t-Dyad.Exact.rebate t)*(m:ℝ))) := by
  rw [classify hr hw hc]
  constructor
  · exact fun hb => (hb.exact_law hw ht.le).2.2
  intro he
  obtain ⟨n,hn,hb⟩ := (Dyad.Exact.equality hr hw ht).mp ⟨hc,he⟩
  rwa [show m = n by exact_mod_cast hn]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
