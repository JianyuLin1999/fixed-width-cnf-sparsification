import SignalLogic

/-!
# A high-rate parallel read scheme from affine lines
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}
namespace Geometry
abbrev Space (K : Type*) := K × K × K
abbrev Label (K : Type*) := K × K
abbrev Bucket (K Z : Type*) := Space K ⊕ Z × Label K
variable [Field K] {s : Z → K} {t u v : Z} {a b : Space K}


def labels (z : K) (a : Space K) : Label K := (a.2.1-a.1*z,a.2.2-a.1*z^2)

def serves (s : Z → K) (a : Space K) (t : Z) : Bucket K Z → Prop
  | .inl x => x ≠ a ∧ labels (s t) x = labels (s t) a
  | .inr b => b = (t,labels (s t) a)

/-- Even repeated requests to the same address are permitted. -/
def clash (s : Z → K) (a : Space K) (t : Z) (b : Space K) (u : Z) : Prop :=
  ∃ c, serves s a t c ∧ serves s b u c

theorem transverse {x : Space K} (h : labels (s t) x = labels (s t) a)
    (g : labels (s u) x = labels (s u) b) :
    (labels (s u) a).1 - (labels (s u) b).1 = (a.1-x.1)*(s t-s u) ∧
    (labels (s u) a).2 - (labels (s u) b).2 =
      ((labels (s u) a).1 - (labels (s u) b).1)*(s t+s u) := by
  simp only [labels,Prod.mk.injEq] at h g ⊢
  constructor
  · linear_combination -h.1 + g.1
  · linear_combination -h.2 + g.2 + (s t+s u)*h.1 - (s t+s u)*g.1

theorem obstruction (hs : Injective s) (h : clash s a t b u) :
    let d := (labels (s u) a).1 - (labels (s u) b).1
    (labels (s u) a).2 - (labels (s u) b).2 = d*(s t+s u) ∧ (d = 0 → t = u) := by
  obtain ⟨x,hx,hy⟩ := h
  rcases x with x | j
  · obtain ⟨hf,hl⟩ := transverse (s:=s) (a:=a) (b:=b) (x:=x) (t:=t) (u:=u) hx.2 hy.2
    refine ⟨hl,?_⟩
    intro hz
    have hh : a.1 ≠ x.1 := by
      intro he
      have h' := hx.2
      simp only [labels,Prod.mk.injEq,he,sub_left_inj] at h'
      exact hx.1 (Prod.ext he.symm (Prod.ext h'.1 h'.2))
    exact hs (sub_eq_zero.mp ((mul_eq_zero.mp (hf.symm.trans hz)).resolve_left (sub_ne_zero.mpr hh)))
  · change j = _ at hx hy
    have hv := Prod.mk.inj (hx.symm.trans hy)
    obtain ⟨rfl,he⟩ := hv
    simp [he]

theorem one_lost (hs : Injective s) (h : clash s a t b u) (h' : clash s a v b u) :
    t = v := by
  obtain ⟨h₁,h₂⟩ := obstruction hs h
  obtain ⟨h₃,h₄⟩ := obstruction hs h'
  by_cases hz : (labels (s u) a).1 - (labels (s u) b).1 = 0
  · exact (h₂ hz).trans (h₄ hz).symm
  exact hs (add_right_cancel (mul_left_cancel₀ hz (h₁.symm.trans h₃)))

omit [Field K] in
theorem bucket_count [Fintype K] [Fintype Z] :
    Fintype.card (Bucket K Z) =
      Fintype.card K ^ 3 + Fintype.card Z * Fintype.card K ^ 2 := by
  simp only [Bucket,Space,Label,Fintype.card_sum,Fintype.card_prod]
  ring

end Geometry

end
end Typical.Circuit
