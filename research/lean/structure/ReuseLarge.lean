import ReuseProduct
import ResponseLaw

/-!
# A large child and a second branch of arbitrary weight
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

theorem Record.guard (hp : Record P U W q b t i x) (hh : Record Q T W q b t j y)
    (hP : ReadTree P U i) (hQ : ReadTree Q T j) (hd : Disjoint U T)
    (hq : 0 < q) (hs : Scale b t (i+j)) (hx' : x ≤ 1/(4*b)) (hy' : 1 ≤ y) :
    Lists (fun X => P X ∨ Q X) (U ∪ T) W q b t (Real.exp (-(slope t (i+j)*x))) := by
  have hb : 0 < b := by linarith [hs.pos]
  have ht := hs.time
  obtain ⟨hx,⟨A,hA,hf,hv⟩,_,f,hu,hL,hc⟩ := hp
  let d := Real.exp (b*t/2*x)
  refine ⟨fun X => if Q X then d else f X,?_,?_,?_⟩
  · intro v hv X
    simp only [mem_union,not_or] at hv
    by_cases h0 : Q X <;> simp [hQ.outside v hv.2,h0,hu v hv.1]
  · intro X hX
    dsimp only
    split
    next =>
      have hm := direct (q:=q) (b:=b) (t:=t) (P:=fun Y => P Y ∨ Q Y) (U:=U ∪ T) (X:=X) (G:=A) (W:=W)
        (fun E he => ⟨(hA _ he).1,(hA _ he).2.trans subset_union_left⟩)
        (fun Y hy hl => .inl (hf Y hy hl))
      refine Menu.relax (q:=q) (b:=b) (t:=t) hm (Real.exp_le_exp.mpr ?_)
      linarith [mul_le_mul_of_nonneg_left ((lower_price hA hq hs.pos).trans hv)
        (show 0 ≤ b*t by positivity)]
    next h0 =>
      exact (hL X hX).change subset_union_left (fun _ _ => Or.inl)
        (fun _ _ h => h.resolve_right (fun hh => h0 (hQ.down hh subset_union_left)))
  · rw [isolate hd hu hQ.outside]
    have hz := accept_nonneg (show 0 ≤ 4*b*q*t by positivity) W Q
    have hz₁ := hh.simple (hs.reduce hQ.bound (by omega)) hQ.bound
    have hz₂ := hz₁.trans (Real.exp_le_exp.mpr (show -(3*t/4*y) ≤ -(3*t/4) by nlinarith))
    have hz₃ := hz₂.trans (Real.exp_le_one_iff.mpr (by linarith))
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hz₃)) le_rfl).trans
      (hs.redirect hP.bound hQ.bound hx hx' hz hz₂)

theorem Record.big (hp : Record P U W q b t i x) (hh : Record Q T W q b t j y)
    (hP : ReadTree P U i) (hQ : ReadTree Q T j) (hd : Disjoint U T)
    (hq : 0 < q) (hs : Scale b t (i+j)) (hxy : x ≤ y) (hy' : 1 ≤ y) :
    Record (fun X => P X ∨ Q X) (U ∪ T) W q b t (i+j) x := by
  have hm := join_accept hp.2.2.1 hh.2.2.1 hd hP.outside hQ.outside hP.bound hQ.bound
    hs.time.le hp.1 hh.1 le_rfl hxy (show x ≤ x*y by nlinarith [hp.1])
  refine ⟨hp.1,?_,hm,?_⟩
  · obtain ⟨A,hA,hf,hv⟩ := hp.2.1
    exact ⟨A,fun E he => ⟨(hA _ he).1,(hA _ he).2.trans subset_union_left⟩,
      fun Y hy hl => .inl (hf Y hy hl),hv⟩
  rcases le_total x (1/(4*b)) with h|h
  · exact hp.guard hh hP hQ hd hq hs h hy'
  obtain ⟨f,hu,hL,hc⟩ := hp.2.2.2
  obtain ⟨g,hv,hK,hc'⟩ := hh.2.2.2
  refine ⟨fun X => f X + g X,hu.add hv,fun X hX => (hL X hX).alternative (hK X hX),?_⟩
  rw [law_add']
  exact (add_le_add hc hc').trans (hs.fork hP.bound hQ.bound h hy' hxy)

theorem Record.join (hp : Record P U W q b t i x) (hh : Record Q T W q b t j y)
    (hP : ReadTree P U i) (hQ : ReadTree Q T j) (hd : Disjoint U T)
    (hq : 0 < q) (hs : Scale b t (i+j)) :
    ∃ z, Record (fun X => P X ∨ Q X) (U ∪ T) W q b t (i+j) z := by
  by_cases h : x ≤ 1 ∧ y ≤ 1
  · exact ⟨_,hp.little hh hP hQ hd hq hs h.1 h.2⟩
  rcases le_total x y with hxy|hxy
  · exact ⟨_,hp.big hh hP hQ hd hq hs hxy (le_of_not_ge
        (fun hy => h ⟨hxy.trans hy,hy⟩))⟩
  have hx' : 1 ≤ x := le_of_not_ge (fun hx => h ⟨hx,hxy.trans hx⟩)
  have hc := hh.big hp hQ hP hd.symm hq (by rwa [add_comm]) hxy hx'
  rw [add_comm,union_comm,show (fun X => Q X ∨ P X) = (fun X => P X ∨ Q X)
    from funext fun _ => propext or_comm] at hc
  exact ⟨_,hc⟩

end
end Flagship.Containers.Routing.Reused
