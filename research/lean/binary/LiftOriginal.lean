import LiftConflicts
import LiftClause

/-!
# When opposite forcing is absent the original pair survives projection
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

def lifted (Y : Alphabet h M) (g : (Fin m → Fin M) → Assignment b) (w : Fin m → Fin M) :
    Fin (m*h) ⊕ Fin b → Bool := Sum.elim (sample Y w) (g w)

def point (b : ℕ) (i : Fin m) (v : Fin h) : Fin (m*h) ⊕ Fin b :=
  Sum.inl (finProdFinEquiv (i,v))

theorem zero_fixed (g : (Fin m → Fin M) → Assignment b) :
    Fixed (lifted Y g) (zeros Y W i v) (point b i v) false :=
  fun _ h => sample_zero.mpr (mem_filter.mp h).2

def exceptions (Y : Alphabet h M) (I : Finset (Fin m))
    (W : Finset (Fin m → Fin M)) (i : Fin m) :=
  cold Y W i ∪ impliesZero Y I W i

theorem free_true (hv : v ∉ exceptions Y I W i) {p : Fin m × Fin h}
    (hp : p.1 ∈ I) (hn : p ≠ (i,v)) {c : Bool}
    (hc : Fixed (lifted Y g) (zeros Y W i v) (.inl (finProdFinEquiv p)) c) :
    c = true := by
  cases c
  · exfalso
    refine hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,p,hp,hn,?_⟩))
    exact fun w hw hk => sample_zero.mp (hc w (mem_filter.mpr ⟨hw,hk⟩))
  rfl

theorem compatible_lifts (hf : Frozen I W) (hg : Pinned g A W)
    (hv : v ∉ exceptions Y I W i) (hu : u ∉ exceptions Y I W i)
    (ho : u ∉ opponents Y W g A i v) :
    Compatible (lifted Y g) (zeros Y W i v) (zeros Y W i u) (point b i v) (point b i u) := by
  obtain ⟨w,hw⟩ := occurs_zero (v := v) (Y := Y) (W := W) (i := i)
    (fun h => hv (mem_union_left _ h))
  obtain ⟨z,hz⟩ := occurs_zero (v := u) (Y := Y) (W := W) (i := i)
    (fun h => hu (mem_union_left _ h))
  intro j hj hk c d hc hd
  rcases j with j | j
  · obtain ⟨p,rfl⟩ := finProdFinEquiv.surjective j
    by_cases hp : p.1 ∈ I
    · have hv' := free_true hv hp (by rintro rfl; exact hj rfl) hc
      have hu' := free_true hu hp (by rintro rfl; exact hk rfl) hd
      exact hv'.trans hu'.symm
    rw [← hc w hw,← hd z hz]
    change sample Y w (finProdFinEquiv p) = sample Y z (finProdFinEquiv p)
    simp only [sample,Equiv.symm_apply_apply,knows,
      hf w (mem_filter.mp hw).1 z (mem_filter.mp hz).1 _ hp]
  by_cases hp : j ∈ A
  · by_contra h
    exact ho (mem_filter.mpr ⟨mem_univ _,j,hp,c,d,hc,hd,h⟩)
  exact (hc w hw).symm.trans ((hg w (mem_filter.mp hw).1 z
    (mem_filter.mp hz).1 j hp).trans (hd z hz))

theorem rejected (hs : Projected.Proj V ⊆ sol (input m Y)) (he : separated Y v u)
    (t : Fin (m*h) ⊕ Fin b → Bool) (hp : t (point b i v) = false)
    (hr : t (point b i u) = false) : ¬ Projected.Sat V t := by
  intro ht
  let x : Assignment (m*h) := fun j => t (.inl j)
  let y : Assignment b := fun j => t (.inr j)
  have hx : x ∈ Projected.Proj V := ⟨y,by
    rw [show Sum.elim x y = t by funext j; cases j <;> rfl]
    exact ht⟩
  obtain ⟨l,hl,hh⟩ := hs hx (clause i v u) (input_iff.mpr ⟨i,v,u,he,rfl⟩)
  simp only [clause,mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact Bool.false_ne_true (hp.symm.trans hh)
  exact Bool.false_ne_true (hr.symm.trans hh)

theorem present (hw : Projected.Width V 2) (hs : Projected.Proj V ⊆ sol (input m Y))
    (ha : ∀ w ∈ W, Projected.Sat V (lifted Y g w)) (hf : Frozen I W) (hg : Pinned g A W)
    (hv : v ∉ exceptions Y I W i) (hu : u ∉ exceptions Y I W i)
    (ho : u ∉ opponents Y W g A i v) (he : separated Y v u) :
    clause i v u ∈ Existential.observed V ∩ input m Y := by
  refine mem_inter.mpr ⟨Existential.mem_observed.mpr ?_,input_iff.mpr ⟨i,v,u,he,rfl⟩⟩
  rw [clause,map_insert,map_singleton]
  apply positivePair hw _ _ _ _ (zero_fixed g) (zero_fixed g) _
    (compatible_lifts hf hg hv hu ho) (rejected hs he)
  · exact occurs_zero (fun h => hv (mem_union_left _ h))
  · exact occurs_zero (fun h => hu (mem_union_left _ h))
  · exact fun w h => ha w (mem_filter.mp h).1
  · exact fun w h => ha w (mem_filter.mp h).1
  simp [point,he.1]

end
end Flagship.Binary.Lift
