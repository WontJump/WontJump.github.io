{
// ---------- the paper, chapter by chapter ----------
// A level: wires f (dom, cod; dom '1' means an object), adjunctions adj, monads mon, generators g,
// rules r (each one a hypothesis or a Mathlib lemma), start [bottom, layers] and goal layers.
// Layers are written 'gen@position'. Every rule can be used in both directions.
const FG={F:['C','D'],G:['D','C']},A0={L:'F',R:'G',eta:'η',eps:'ε'};
const M1={T:'T',e:'e',m:'m'},M2={T:'Tp',e:'e2',m:'m2',en:'η′',mn:'μ′',eln:"η'",mln:"μ'",sfx:"'"},M3={T:'Tpp',e:'e3',m:'m3',en:'η″',mn:'μ″',eln:"η''",mln:"μ''",sfx:"''"};
const CH=[
 {t:'Introduction',s:'§1',about:'Marsden opens with one fact proved three ways: by pasting diagrams, by calculation, and with strings. Here it is with strings.'},
 {t:'The graphical approach',s:'§2',about:'Strings are functors, beads are natural transformations, and an object is a string coming in from the right. Naturality and the interchange law become one rule: things that share no string slide past each other.'},
 {t:'Adjunctions',s:'§3',about:'Units and counits bend strings. The snake equations straighten them, and every other result in the section comes from bending and unbending: composite adjunctions, wire bending, the universal arrow, mates and adjoint squares.'},
 {t:'Monads',s:'§4',about:'A monad is a string that merges (μ) and starts from nothing (η). This chapter covers the whole of section 4: monads from adjunctions, monad morphisms, Eilenberg–Moore algebras, Kleisli categories, morphisms between monads on different categories, and distributive laws.'},
 {t:'Representable functors',s:'§5',about:'Section 5 turns natural isomorphisms of hom-sets into rules for pushing maps in and out of boxes. Its two worked examples are playable here: the hom-set bijection of an adjunction, and the fusion law for Kan extensions. The general box notation for Set-valued functors is not.'},
 {t:'Limits and colimits',s:'§6',about:'Universal properties say two maps are equal when they agree after projecting, or are both homomorphisms. Each level starts by using that property, which is a line of Lean, and leaves you a diagram to rewrite. Products use Mathlib’s own products.'},
 {t:'Bifunctors',s:'§7',about:'A bifunctor S(X, Y) is handled by fixing one argument: S(X, −) is a string, and S(f, −) is a bead on it. Naturality in the fixed argument becomes an extra rule. In Lean, S is curried exactly the same way.'},
 {t:'Beyond the paper',s:'Extra',about:'Results the paper doesn’t prove but its methods handle: naturality of the unit, a comonad, and uniqueness of adjoints.'}];

const LV=[
// ---------- 1 Introduction ----------
{ch:0,name:'Algebra homomorphisms',ref:'Example 1.1',stmt:'F(h) ∘ F(a) ∘ α<sub>X</sub> = F(a′) ∘ α<sub>Y</sub> ∘ T′F(h)',
 blurb:'h : X → Y is a homomorphism of T-algebras a and a′, and α : T′F ⇒ FT. Then F(h) is a homomorphism of T′-algebras. The object X is the grey string on the right; h and the algebras are beads on it.',
 hint:'Use that h is a homomorphism to move h below a′, then slide h past α.',
 f:{Tp:['D','D'],F:['C','D'],T:['C','C'],X:['1','C'],Y:['1','C']},
 g:{al:['α',['Tp','F'],['F','T']],a:['a',['T','X'],['X']],a2:['a′',['T','Y'],['Y'],{ln:"a'"}],h:['h',['X'],['Y']]},
 r:[{id:'hh',name:'h is a homomorphism',eq:'h ∘ a = a′ ∘ T(h)',dom:['T','X'],lhs:'a@0 h@0',rhs:'h@1 a2@0'}],
 start:[['Tp','F','X'],'al@0 a@1 h@1'],goal:'h@2 al@0 a2@1'},

// ---------- 2 The graphical approach ----------
{ch:1,name:'Naturality',ref:'§2.1',stmt:'α<sub>Y</sub> ∘ F(f) = G(f) ∘ α<sub>X</sub>',
 blurb:'A morphism f : X → Y is a bead on the object string. A natural transformation α : F ⇒ G is a bead on F. Naturality says they slide past each other.',
 hint:'Pull f up past α.',
 f:{F:['C','D'],G:['C','D'],X:['1','C'],Y:['1','C']},g:{al:['α',['F'],['G']],fx:['f',['X'],['Y']]},
 start:[['F','X'],'fx@1 al@0'],goal:'al@0 fx@1'},
{ch:1,name:'Interchange',ref:'§2',stmt:'H′β ∘ αK = αK′ ∘ Hβ',
 blurb:'Beads on different strings don’t interact, so doing α first or β first gives the same thing. This is the interchange law. Put β below α.',
 hint:'Pull α up, or β down.',
 f:{H:['B','C'],Hp:['B','C'],K:['A','B'],Kp:['A','B']},g:{a:['α',['H'],['Hp']],b:['β',['K'],['Kp']]},
 start:[['H','K'],'a@0 b@1'],goal:'b@1 a@0'},
{ch:1,name:'Sliding',ref:'§2.1',stmt:'α ∘ β ∘ f = f ∘ β ∘ α, drawn on F G X',
 blurb:'Two natural transformations and a morphism, stacked the wrong way up. Reverse the stack, one swap at a time.',
 hint:'It takes three swaps, like sorting three cards.',
 f:{F:['D','E'],Fp:['D','E'],G:['C','D'],Gp:['C','D'],X:['1','C'],Y:['1','C']},g:{a:['α',['F'],['Fp']],b:['β',['G'],['Gp']],fx:['f',['X'],['Y']]},
 start:[['F','G','X'],'fx@2 b@1 a@0'],goal:'a@0 b@1 fx@2'},
{ch:1,name:'Eckmann–Hilton',ref:'§2',stmt:'α ∘ β ∘ γ = γ ∘ β ∘ α, for α, β, γ : 1 ⇒ 1',
 blurb:'Natural transformations from the identity functor to itself are beads with no string. They float in their region and slide around each other, so they all commute. Reverse the stack.',
 hint:'Pull a bead up or down past its neighbour. It takes three swaps.',
 f:{},base:'C',eh:true,g:{a:['α',[],[],{cat:'C'}],b:['β',[],[],{cat:'C'}],gm:['γ',[],[],{cat:'C'}]},
 start:[[],'gm@0 b@0 a@0'],goal:'a@0 b@0 gm@0'},

// ---------- 3 Adjunctions ----------
{ch:2,name:'The snake',ref:'Definition 3.1 (5a)',stmt:'εF ∘ Fη = 1<sub>F</sub>',
 blurb:'F ⊣ G. Going up, the string is F; over the cap (the counit ε) it comes back down as G, and through the cup (the unit η) it turns back into F. Pull the zigzag straight.',
 hint:'Grab the middle of the string and pull it sideways, towards where a straight string would be. Or click the rule in the list.',
 f:FG,adj:[A0],start:[['F'],'u0@1 c0@0'],goal:''},
{ch:2,name:'The other snake',ref:'Definition 3.1 (5b)',stmt:'Gε ∘ ηG = 1<sub>G</sub>',
 blurb:'The second snake equation runs the other way, on G.',hint:'Pull it straight.',
 f:FG,adj:[A0],start:[['G'],'u0@0 c0@1'],goal:''},
{ch:2,name:'Adjunctions compose (5a)',ref:'Lemma 3.2',stmt:'F′F ⊣ GG′: the composite snake on F′F is the identity',
 blurb:'F ⊣ G and F′ ⊣ G′ compose. The composite’s unit and counit are nested pairs of bends. Straighten both strings.',
 hint:'The inner cup η′ and the inner cap ε belong to different adjunctions. Swap their heights first, then two zigzags appear.',
 f:{F:['C','D'],G:['D','C'],Fp:['D','E'],Gp:['E','D']},adj:[A0,{L:'Fp',R:'Gp',eta:'η′',eps:'ε′'}],
 start:[['Fp','F'],'u0@2 u1@3 c0@1 c1@0'],goal:''},
{ch:2,name:'Adjunctions compose (5b)',ref:'Lemma 3.2',stmt:'F′F ⊣ GG′: the composite snake on GG′ is the identity',
 blurb:'The paper calls the snake equations for the composite “trivial to show”. Here is the second one.',
 hint:'Again, two bends from different adjunctions are in each other’s way. Swap them.',
 f:{F:['C','D'],G:['D','C'],Fp:['D','E'],Gp:['E','D']},adj:[A0,{L:'Fp',R:'Gp',eta:'η′',eps:'ε′'}],
 start:[['G','Gp'],'u0@0 u1@1 c0@3 c1@2'],goal:''},
{ch:2,name:'Bending is a bijection',ref:'Definition 3.3',stmt:'(σ<sup>⊳</sup>)<sup>⊲</sup> = σ',
 blurb:'σ : F′H ⇒ KF. Bending its F′ string down with η′ gives σ<sup>⊳</sup> : H ⇒ G′KF; bending it back up with ε′ should give σ again.',
 hint:'Slide the cap down past σ, then straighten.',
 f:{F:['C','D'],G:['D','C'],Fp:['Cp','Dp'],Gp:['Dp','Cp'],H:['C','Cp'],K:['D','Dp']},
 adj:[A0,{L:'Fp',R:'Gp',eta:'η′',eps:'ε′'}],g:{s:['σ',['Fp','H'],['K','F']]},
 start:[['Fp','H'],'u1@1 s@2 c1@0'],goal:'s@0'},
{ch:2,name:'All the way round',ref:'Lemma 3.5',stmt:'σ<sup>⊳⊳⊳⊳</sup> = σ',
 blurb:'Moving σ right four times bends one string down on each side and the other up. The paper says this is straightforward. Show it.',
 hint:'Get σ below the cup η, then each bend meets its partner.',
 f:{F:['C','D'],G:['D','C'],Fp:['Cp','Dp'],Gp:['Dp','Cp'],H:['C','Cp'],K:['D','Dp']},
 adj:[A0,{L:'Fp',R:'Gp',eta:'η′',eps:'ε′'}],g:{s:['σ',['Fp','H'],['K','F']]},
 start:[['Fp','H'],'u0@2 u1@1 s@2 c0@3 c1@0'],goal:'s@0'},
{ch:2,name:'The universal arrow',ref:'Lemma 3.6',stmt:'G(f̂) ∘ η<sub>X</sub> = f, where f̂ = ε<sub>Y</sub> ∘ F(f)',
 blurb:'Every f : X → GY factors through the unit η. The map f̂ : FX → Y is f with its G string bent down by ε.',
 hint:'Slide f below the cup, then straighten the G string.',
 f:{F:['C','D'],G:['D','C'],X:['1','C'],Y:['1','D']},adj:[A0],g:{fx:['f',['X'],['G','Y']]},
 start:[['X'],'u0@0 fx@2 c0@1'],goal:'fx@0'},
{ch:2,name:'Mates',ref:'Lemma 3.8',stmt:'(α*)* = α',
 blurb:'α : F ⇒ F′, with F ⊣ G and F′ ⊣ G′. On a string running downwards α is drawn upside down: that is its mate α* : G′ ⇒ G. Here α* sits inside a snake. Straighten the string.',
 hint:'The cup and the cap belong to different adjunctions, so they can’t cancel yet. Pull α around the cup first: it turns the right way up and the cup becomes η. Then line the bends up.',
 f:{F:['C','D'],Fp:['C','D'],G:['D','C'],Gp:['D','C']},adj:[A0,{L:'Fp',R:'Gp',eta:'η′',eps:'ε′'}],
 g:{a:['α',['F'],['Fp']]},mates:[['a',0,1]],start:[['F'],'u1@1 a_@1 c0@0'],goal:'a@0'},
{ch:2,name:'Mates compose',ref:'Definition 3.10',stmt:'(β ∘ α)* = α* ∘ β*',
 blurb:'α : F ⇒ F′ and β : F′ ⇒ F″, with F ⊣ G, F′ ⊣ G′ and F″ ⊣ G″. On the left is the mate of the composite: both beads sit inside one big turn. Pull them around the corner one at a time.',
 hint:'Take β around the cap first, then α. Once both are upside down, slide them below the cup and straighten.',
 f:{F:['C','D'],Fp:['C','D'],Fpp:['C','D'],G:['D','C'],Gp:['D','C'],Gpp:['D','C']},adj:[A0,{L:'Fp',R:'Gp',eta:'η′',eps:'ε′'},{L:'Fpp',R:'Gpp',eta:'η″',eps:'ε″'}],
 g:{a:['α',['F'],['Fp']],b:['β',['Fp'],['Fpp']]},mates:[['a',0,1],['b',1,2]],
 start:[['Gpp'],'u0@0 a@1 b@1 c2@1'],goal:'b_@0 a_@0'},
{ch:2,name:'Conjugate pairs',ref:'Lemma 3.12',stmt:'(7a) ⟹ (7b): ε₂K ∘ F₂σ<sub>r</sub> = Kε₁ ∘ σ<sub>l</sub>G₁',
 blurb:'An adjoint square: F₁ ⊣ G₁, F₂ ⊣ G₂, and σ<sub>l</sub>, σ<sub>r</sub> related by the sliding equation (7a). Prove the other sliding equation (7b). You will need to put a zigzag in before you can take one out.',
 hint:'Insert a snake on the G₁ string below σᵣ. Slide its cap out of the way, use (7a) backwards, then straighten the F₂ string.',
 f:{F1:['C1','D1'],G1:['D1','C1'],F2:['C2','D2'],G2:['D2','C2'],H:['C1','C2'],K:['D1','D2']},
 adj:[{L:'F1',R:'G1',eta:'η₁',eps:'ε₁',ln:'adj1'},{L:'F2',R:'G2',eta:'η₂',eps:'ε₂',ln:'adj2'}],
 g:{sl:['σₗ',['F2','H'],['K','F1'],{ln:'σl'}],sr:['σᵣ',['H','G1'],['G2','K'],{ln:'σr'}]},
 r:[{id:'h7a',name:'(7a)',eq:'G₂σₗ ∘ η₂H = σᵣF₁ ∘ Hη₁',dom:['H'],lhs:'u1@0 sl@1',rhs:'u0@1 sr@0'}],insert:['tri0b'],
 start:[['F2','H','G1'],'sr@1 c1@0'],goal:'sl@0 c0@1'},
{ch:2,name:'Adjoint squares compose',ref:'Proposition 3.13',stmt:'Vertical composites of conjugate pairs satisfy (7a)',
 blurb:'Two adjoint squares stacked: (σ<sub>l</sub>, σ<sub>r</sub>) on top of (τ<sub>l</sub>, τ<sub>r</sub>), with composite adjunctions F₃F₁ ⊣ G₁G₃ and F₄F₂ ⊣ G₂G₄. Each square satisfies (7a); show the composite square does too.',
 hint:'Use (7a) for σ, then (7a) for τ. A bead or two has to get out of the way first.',
 f:{F1:['C1','D1'],G1:['D1','C1'],F2:['C2','D2'],G2:['D2','C2'],F3:['D1','E1'],G3:['E1','D1'],F4:['D2','E2'],G4:['E2','D2'],H:['C1','C2'],J:['D1','D2'],K:['E1','E2']},
 adj:[{L:'F1',R:'G1',eta:'η₁',eps:'ε₁',ln:'adj1'},{L:'F2',R:'G2',eta:'η₂',eps:'ε₂',ln:'adj2'},{L:'F3',R:'G3',eta:'η₃',eps:'ε₃',ln:'adj3'},{L:'F4',R:'G4',eta:'η₄',eps:'ε₄',ln:'adj4'}],
 g:{sl:['σₗ',['F2','H'],['J','F1'],{ln:'σl'}],sr:['σᵣ',['H','G1'],['G2','J'],{ln:'σr'}],tl:['τₗ',['F4','J'],['K','F3'],{ln:'τl'}],tr:['τᵣ',['J','G3'],['G4','K'],{ln:'τr'}]},
 r:[{id:'h7aσ',name:'(7a) for σ',eq:'G₂σₗ ∘ η₂H = σᵣF₁ ∘ Hη₁',dom:['H'],lhs:'u1@0 sl@1',rhs:'u0@1 sr@0'},
    {id:'h7aτ',name:'(7a) for τ',eq:'G₄τₗ ∘ η₄J = τᵣF₃ ∘ Jη₃',dom:['J'],lhs:'u3@0 tl@1',rhs:'u2@1 tr@0'}],
 start:[['H'],'u1@0 u3@1 sl@3 tl@2'],goal:'u0@1 u2@2 sr@0 tr@1'},

// ---------- 4 Monads ----------
{ch:3,name:'A monoid of functors',ref:'Definition 4.1',stmt:'μ ∘ Tμ ∘ TηT ∘ ηT = 1<sub>T</sub>',
 blurb:'A monad is a string T that can merge (μ) and start from nothing (η), with unit and associativity laws. Two units are merged in here. Get rid of them.',
 hint:'An η that runs straight into μ cancels, on either side.',
 f:{T:['C','C']},mon:[M1],start:[['T'],'e@0 e@2 m@1 m@0'],goal:''},
{ch:3,name:'Associativity, four strings',ref:'Definition 4.1 (9)',stmt:'μ ∘ Tμ ∘ TTμ = μ ∘ μT ∘ μTT',
 blurb:'Merging four copies of T from the right equals merging them from the left. Associativity only rebrackets three strings at a time.',
 hint:'Apply associativity, slide a μ past another, and repeat.',
 f:{T:['C','C']},mon:[M1],start:[['T','T','T','T'],'m@2 m@1 m@0'],goal:'m@0 m@0 m@0'},
{ch:3,name:'Adjunctions give monads: left unit',ref:'Lemma 4.2',stmt:'μ ∘ ηT = 1<sub>T</sub>, where T = GF and μ = GεF',
 blurb:'Any adjunction F ⊣ G gives a monad T = GF with unit η and multiplication GεF. Its unit law is a snake in disguise.',
 hint:'The zigzag runs on G. Pull it straight.',
 f:FG,adj:[A0],start:[['G','F'],'u0@0 c0@1'],goal:''},
{ch:3,name:'Adjunctions give monads: right unit',ref:'Lemma 4.2',stmt:'μ ∘ Tη = 1<sub>T</sub>, where T = GF and μ = GεF',
 blurb:'The other unit law is the other snake.',hint:'This zigzag runs on F.',
 f:FG,adj:[A0],start:[['G','F'],'u0@2 c0@1'],goal:''},
{ch:3,name:'Adjunctions give monads: associativity',ref:'Lemma 4.2',stmt:'μ ∘ Tμ = μ ∘ μT',
 blurb:'Multiplying three copies of T = GF. Both bracketings use the same two counits, in the other order. The paper says this follows directly from naturality.',
 hint:'The two caps share no string, so they can swap heights.',
 f:FG,adj:[A0],start:[['G','F','G','F','G','F'],'c0@3 c0@1'],goal:'c0@1 c0@1'},
{ch:3,name:'Monad morphisms compose: unit',ref:'Lemma 4.4',stmt:'τ ∘ σ ∘ η = η″',
 blurb:'σ : T ⇒ T′ and τ : T′ ⇒ T″ are monad morphisms, so each one turns a unit into a unit (10a). So does their composite.',
 hint:'Use (10a) for σ, then for τ.',
 f:{T:['C','C'],Tp:['C','C'],Tpp:['C','C']},base:'C',mon:[{...M1,laws:0},{...M2,laws:0},{...M3,laws:0}],
 g:{s:['σ',['T'],['Tp']],t:['τ',['Tp'],['Tpp']]},
 r:[{id:'σ_unit',name:'(10a) for σ',eq:'σ ∘ η = η′',dom:[],cat:'C',lhs:'e@0 s@0',rhs:'e2@0'},{id:'τ_unit',name:'(10a) for τ',eq:'τ ∘ η′ = η″',dom:[],cat:'C',lhs:'e2@0 t@0',rhs:'e3@0'}],
 start:[[],'e@0 s@0 t@0'],goal:'e3@0'},
{ch:3,name:'Monad morphisms compose: multiplication',ref:'Lemma 4.4',stmt:'τσ ∘ μ = μ″ ∘ (τσ)(τσ)',
 blurb:'A monad morphism commutes with multiplication (10b): μ followed by σ is σ on both strings followed by μ′. Show the composite does too.',
 hint:'Push the multiplication up through σ, then through τ, then tidy the beads.',
 f:{T:['C','C'],Tp:['C','C'],Tpp:['C','C']},mon:[{...M1,laws:0},{...M2,laws:0},{...M3,laws:0}],
 g:{s:['σ',['T'],['Tp']],t:['τ',['Tp'],['Tpp']]},
 r:[{id:'σ_mul',name:'(10b) for σ',eq:'σ ∘ μ = μ′ ∘ σσ',dom:['T','T'],lhs:'m@0 s@0',rhs:'s@1 s@0 m2@0'},{id:'τ_mul',name:'(10b) for τ',eq:'τ ∘ μ′ = μ″ ∘ ττ',dom:['Tp','Tp'],lhs:'m2@0 t@0',rhs:'t@1 t@0 m3@0'}],
 start:[['T','T'],'m@0 s@0 t@0'],goal:'s@1 t@1 s@0 t@0 m3@0'},
{ch:3,name:'Eilenberg–Moore: one way back',ref:'Proposition 4.6',stmt:'(a ∘ T(f)) ∘ η<sub>X</sub> = f',
 blurb:'a : TY → Y is an Eilenberg–Moore algebra: a ∘ η = 1 (11a) and a ∘ μ = a ∘ T(a) (11b). A map f : X → Y transposes to the homomorphism a ∘ T(f) from the free algebra. Restricting along η gives f back.',
 hint:'Slide f below η, then use (11a).',
 f:{T:['C','C'],X:['1','C'],Y:['1','C']},mon:[M1],g:{a:['a',['T','Y'],['Y']],fx:['f',['X'],['Y']]},
 r:[{id:'alg_unit',name:'(11a)',eq:'a ∘ η = 1',dom:['Y'],lhs:'e@0 a@0',rhs:''},{id:'alg_assoc',name:'(11b)',eq:'a ∘ μ = a ∘ Ta',dom:['T','T','Y'],lhs:'m@0 a@0',rhs:'a@1 a@0'}],
 start:[['X'],'e@0 fx@1 a@0'],goal:'fx@0'},
{ch:3,name:'Eilenberg–Moore: the other way',ref:'Proposition 4.6',stmt:'a ∘ T(h ∘ η<sub>X</sub>) = h',
 blurb:'Now h : TX → Y is a homomorphism from the free algebra μ<sub>X</sub> to a. Restrict it along η and extend again: you get h back.',
 hint:'Use that h is a homomorphism backwards, then a unit law.',
 f:{T:['C','C'],X:['1','C'],Y:['1','C']},mon:[M1],g:{a:['a',['T','Y'],['Y']],h:['h',['T','X'],['Y']]},
 r:[{id:'hom',name:'h is a homomorphism',eq:'h ∘ μ = a ∘ T(h)',dom:['T','T','X'],lhs:'m@0 h@0',rhs:'h@1 a@0'}],
 start:[['T','X'],'e@1 h@1 a@0'],goal:'h@0'},
{ch:3,name:'Eilenberg–Moore: transposes are homomorphisms',ref:'Proposition 4.6',stmt:'(a ∘ T(f)) ∘ μ = a ∘ T(a ∘ T(f))',
 blurb:'The transpose a ∘ T(f) really is a homomorphism from the free algebra.',
 hint:'Slide f below μ, then use (11b).',
 f:{T:['C','C'],X:['1','C'],Y:['1','C']},mon:[M1],g:{a:['a',['T','Y'],['Y']],fx:['f',['X'],['Y']]},
 r:[{id:'alg_unit',name:'(11a)',eq:'a ∘ η = 1',dom:['Y'],lhs:'e@0 a@0',rhs:''},{id:'alg_assoc',name:'(11b)',eq:'a ∘ μ = a ∘ Ta',dom:['T','T','Y'],lhs:'m@0 a@0',rhs:'a@1 a@0'}],
 start:[['T','T','X'],'m@0 fx@1 a@0'],goal:'fx@2 a@1 a@0'},
{ch:3,name:'Restriction: unit',ref:'Proposition 4.7',stmt:'(a ∘ σ<sub>X</sub>) ∘ η<sub>X</sub> = 1<sub>X</sub>',
 blurb:'A monad morphism σ : T ⇒ T′ turns a T′-algebra a into a T-algebra a ∘ σ. Check its unit law.',
 hint:'Use (10a), then (11a).',
 f:{T:['C','C'],Tp:['C','C'],X:['1','C']},mon:[{...M1,laws:0},{...M2,laws:0}],g:{s:['σ',['T'],['Tp']],a:['a',['Tp','X'],['X']]},
 r:[{id:'σ_unit',name:'(10a)',eq:'σ ∘ η = η′',dom:[],cat:'C',lhs:'e@0 s@0',rhs:'e2@0'},{id:'σ_mul',name:'(10b)',eq:'σ ∘ μ = μ′ ∘ σσ',dom:['T','T'],lhs:'m@0 s@0',rhs:'s@1 s@0 m2@0'},
    {id:'alg_unit',name:'(11a)',eq:'a ∘ η′ = 1',dom:['X'],lhs:'e2@0 a@0',rhs:''},{id:'alg_assoc',name:'(11b)',eq:'a ∘ μ′ = a ∘ T′a',dom:['Tp','Tp','X'],lhs:'m2@0 a@0',rhs:'a@1 a@0'}],
 start:[['X'],'e@0 s@0 a@0'],goal:''},
{ch:3,name:'Restriction: multiplication',ref:'Proposition 4.7',stmt:'(aσ) ∘ μ = (aσ) ∘ T(aσ)',
 blurb:'And its associativity law.',hint:'Use (10b), then (11b), then slide a bead.',
 f:{T:['C','C'],Tp:['C','C'],X:['1','C']},mon:[{...M1,laws:0},{...M2,laws:0}],g:{s:['σ',['T'],['Tp']],a:['a',['Tp','X'],['X']]},
 r:[{id:'σ_unit',name:'(10a)',eq:'σ ∘ η = η′',dom:[],cat:'C',lhs:'e@0 s@0',rhs:'e2@0'},{id:'σ_mul',name:'(10b)',eq:'σ ∘ μ = μ′ ∘ σσ',dom:['T','T'],lhs:'m@0 s@0',rhs:'s@1 s@0 m2@0'},
    {id:'alg_unit',name:'(11a)',eq:'a ∘ η′ = 1',dom:['X'],lhs:'e2@0 a@0',rhs:''},{id:'alg_assoc',name:'(11b)',eq:'a ∘ μ′ = a ∘ T′a',dom:['Tp','Tp','X'],lhs:'m2@0 a@0',rhs:'a@1 a@0'}],
 start:[['T','T','X'],'m@0 s@0 a@0'],goal:'s@1 a@1 s@0 a@0'},
{ch:3,name:'Kleisli identities',ref:'Definition 4.8',stmt:'η • (f • η) = f',
 blurb:'In the Kleisli category a map X → Y is a map f : X → TY, and g • f = μ ∘ T(g) ∘ f. The unit η is the identity on both sides.',
 hint:'Cancel the η that runs into μ, then slide the other η past f.',
 f:{T:['C','C'],X:['1','C'],Y:['1','C']},mon:[M1],g:{fx:['f',['X'],['T','Y']]},
 start:[['X'],'e@0 fx@1 m@0 e@1 m@0'],goal:'fx@0'},
{ch:3,name:'Kleisli associativity',ref:'Definition 4.8',stmt:'(h • g) • f = h • (g • f)',
 blurb:'Kleisli composition is associative because μ is.',
 hint:'Associativity, then slide h past a μ.',
 f:{T:['C','C'],X:['1','C'],Y:['1','C'],Z:['1','C'],W:['1','C']},mon:[M1],g:{fx:['f',['X'],['T','Y']],gx:['g',['Y'],['T','Z']],hx:['h',['Z'],['T','W']]},
 start:[['X'],'fx@0 gx@1 hx@2 m@1 m@0'],goal:'fx@0 gx@1 m@0 hx@1 m@0'},
{ch:3,name:'The Kleisli adjunction',ref:'Proposition 4.9',stmt:'V(g • f) = V(g) ∘ V(f), where V(f) = μ ∘ T(f)',
 blurb:'V sends a Kleisli map to a map between free algebras. It preserves composition.',
 hint:'Associativity, then slide g past μ.',
 f:{T:['C','C'],X:['1','C'],Y:['1','C'],Z:['1','C']},mon:[M1],g:{fx:['f',['X'],['T','Y']],gx:['g',['Y'],['T','Z']]},
 start:[['T','X'],'fx@1 gx@2 m@1 m@0'],goal:'fx@1 m@0 gx@1 m@0'},
{ch:3,name:'Kleisli functors from monad morphisms',ref:'Proposition 4.10',stmt:'σ ∘ (g • f) = (σ ∘ g) •′ (σ ∘ f)',
 blurb:'A monad morphism σ : T ⇒ T′ gives a functor between the Kleisli categories, f ↦ σ ∘ f. It preserves composition.',
 hint:'Push μ through σ with (10b), then sort the beads.',
 f:{T:['C','C'],Tp:['C','C'],X:['1','C'],Y:['1','C'],Z:['1','C']},mon:[{...M1,laws:0},{...M2,laws:0}],g:{s:['σ',['T'],['Tp']],fx:['f',['X'],['T','Y']],gx:['g',['Y'],['T','Z']]},
 r:[{id:'σ_mul',name:'(10b)',eq:'σ ∘ μ = μ′ ∘ σσ',dom:['T','T'],lhs:'m@0 s@0',rhs:'s@1 s@0 m2@0'}],
 start:[['X'],'fx@0 gx@1 m@0 s@0'],goal:'fx@0 s@0 gx@1 s@1 m2@0'},
{ch:3,name:'Lifting algebras: unit',ref:'Proposition 4.12',stmt:'F(a) ∘ φ<sub>X</sub> ∘ η′<sub>FX</sub> = 1<sub>FX</sub>',
 blurb:'A morphism of monads (F, φ) from T on 𝒞 to T′ on 𝒟 has φ : T′F ⇒ FT satisfying (12a) and (12b). It sends a T-algebra a to the T′-algebra F(a) ∘ φ. Check the unit law.',
 hint:'Use (12a), then (11a) under F.',
 f:{F:['C','D'],T:['C','C'],Tp:['D','D'],X:['1','C']},mon:[M1,M2],g:{ph:['φ',['Tp','F'],['F','T']],a:['a',['T','X'],['X']]},
 r:[{id:'φ_unit',name:'(12a)',eq:'φ ∘ η′F = Fη',dom:['F'],lhs:'e2@0 ph@0',rhs:'e@1'},{id:'φ_mul',name:'(12b)',eq:'φ ∘ μ′F = Fμ ∘ φT ∘ T′φ',dom:['Tp','Tp','F'],lhs:'m2@0 ph@0',rhs:'ph@1 ph@0 m@1'},
    {id:'alg_unit',name:'(11a)',eq:'a ∘ η = 1',dom:['X'],lhs:'e@0 a@0',rhs:''},{id:'alg_assoc',name:'(11b)',eq:'a ∘ μ = a ∘ Ta',dom:['T','T','X'],lhs:'m@0 a@0',rhs:'a@1 a@0'}],
 start:[['F','X'],'e2@0 ph@0 a@1'],goal:''},
{ch:3,name:'Lifting algebras: multiplication',ref:'Proposition 4.12',stmt:'b ∘ μ′ = b ∘ T′(b), where b = F(a) ∘ φ<sub>X</sub>',
 blurb:'And the associativity law for the lifted algebra.',
 hint:'Use (12b), then (11b) under F, then slide a bead.',
 f:{F:['C','D'],T:['C','C'],Tp:['D','D'],X:['1','C']},mon:[M1,M2],g:{ph:['φ',['Tp','F'],['F','T']],a:['a',['T','X'],['X']]},
 r:[{id:'φ_unit',name:'(12a)',eq:'φ ∘ η′F = Fη',dom:['F'],lhs:'e2@0 ph@0',rhs:'e@1'},{id:'φ_mul',name:'(12b)',eq:'φ ∘ μ′F = Fμ ∘ φT ∘ T′φ',dom:['Tp','Tp','F'],lhs:'m2@0 ph@0',rhs:'ph@1 ph@0 m@1'},
    {id:'alg_unit',name:'(11a)',eq:'a ∘ η = 1',dom:['X'],lhs:'e@0 a@0',rhs:''},{id:'alg_assoc',name:'(11b)',eq:'a ∘ μ = a ∘ Ta',dom:['T','T','X'],lhs:'m@0 a@0',rhs:'a@1 a@0'}],
 start:[['Tp','Tp','F','X'],'m2@0 ph@0 a@1'],goal:'ph@1 a@2 ph@0 a@1'},
{ch:3,name:'Kleisli functors from Monad* morphisms',ref:'Proposition 4.15',stmt:'F(q • p) ↦ F(q) •′ F(p), where F(p) = φ ∘ F(p)',
 blurb:'Now φ : FT ⇒ T′F goes the other way, satisfying (13a) and (13b). It sends a Kleisli map p : X → TY to φ ∘ F(p). Composition is preserved.',
 hint:'Use (13b), then slide q past φ.',
 f:{F:['C','D'],T:['C','C'],Tp:['D','D'],X:['1','C'],Y:['1','C'],Z:['1','C']},mon:[{...M1,laws:0},{...M2,laws:0}],
 g:{ph:['φ',['F','T'],['Tp','F']],px:['p',['X'],['T','Y']],qx:['q',['Y'],['T','Z']]},
 r:[{id:'φ_unit',name:'(13a)',eq:'φ ∘ Fη = η′F',dom:['F'],lhs:'e@1 ph@0',rhs:'e2@0'},{id:'φ_mul',name:'(13b)',eq:'φ ∘ Fμ = μ′F ∘ T′φ ∘ φT',dom:['F','T','T'],lhs:'m@1 ph@0',rhs:'ph@0 ph@1 m2@0'}],
 start:[['F','X'],'px@1 qx@2 m@1 ph@0'],goal:'px@1 ph@0 qx@2 ph@1 m2@0'},
{ch:3,name:'Composite monads: unit',ref:'Proposition 4.20',stmt:'μ<sub>T′T</sub> ∘ η<sub>T′T</sub>T′T = 1',
 blurb:'A distributive law δ : TT′ ⇒ T′T lets η and μ slide through it, (15a) to (15d). Then T′T is a monad, with multiplication μ′ and μ joined by δ. Check a unit law.',
 hint:'Slide η′ out of the way, let η pass through δ with (15b), then cancel the units.',
 f:{T:['C','C'],Tp:['C','C']},mon:[M1,M2],g:{d:['δ',['T','Tp'],['Tp','T']]},
 r:[{id:'d15a',name:'(15a)',eq:'δ ∘ Tη′ = η′T',dom:['T'],lhs:'e2@1 d@0',rhs:'e2@0'},{id:'d15b',name:'(15b)',eq:'δ ∘ ηT′ = T′η',dom:['Tp'],lhs:'e@0 d@0',rhs:'e@1'},
    {id:'d15c',name:'(15c)',eq:'δ ∘ Tμ′ = μ′T ∘ T′δ ∘ δT′',dom:['T','Tp','Tp'],lhs:'m2@1 d@0',rhs:'d@0 d@1 m2@0'},{id:'d15d',name:'(15d)',eq:'δ ∘ μT′ = T′μ ∘ δT ∘ Tδ',dom:['T','T','Tp'],lhs:'m@0 d@0',rhs:'d@1 d@0 m@1'}],
 start:[['Tp','T'],'e@0 e2@0 d@1 m2@0 m@1'],goal:''},
{ch:3,name:'Composite monads: associativity',ref:'Proposition 4.20',stmt:'μ<sub>T′T</sub> ∘ μ<sub>T′T</sub>T′T = μ<sub>T′T</sub> ∘ T′Tμ<sub>T′T</sub>',
 blurb:'The paper calls this “a more interesting exercise in manipulating string diagrams”. Six strings, two copies of the composite multiplication. Rebracket them.',
 hint:'Push the lower μ′ and μ through the upper δ with (15c) and (15d), then use associativity of μ and μ′.',
 f:{T:['C','C'],Tp:['C','C']},mon:[M1,M2],g:{d:['δ',['T','Tp'],['Tp','T']]},
 r:[{id:'d15c',name:'(15c)',eq:'δ ∘ Tμ′ = μ′T ∘ T′δ ∘ δT′',dom:['T','Tp','Tp'],lhs:'m2@1 d@0',rhs:'d@0 d@1 m2@0'},{id:'d15d',name:'(15d)',eq:'δ ∘ μT′ = T′μ ∘ δT ∘ Tδ',dom:['T','T','Tp'],lhs:'m@0 d@0',rhs:'d@1 d@0 m@1'}],
 start:[['Tp','T','Tp','T','Tp','T'],'d@1 m2@0 m@1 d@1 m2@0 m@1'],goal:'d@3 m2@2 m@3 d@1 m2@0 m@1'},
{ch:3,name:'Lifting T′: the unit',ref:'Proposition 4.21',stmt:'η′ is a map of T-algebras a → T′a ∘ δ',
 blurb:'A distributive law lifts T′ to the Eilenberg–Moore category of T. The lifted algebra on T′X is T′(a) ∘ δ. The unit η′ is a homomorphism into it.',
 hint:'Slide η′ past a, then use (15a).',
 f:{T:['C','C'],Tp:['C','C'],X:['1','C']},mon:[{...M1,laws:0},{...M2,laws:0}],g:{d:['δ',['T','Tp'],['Tp','T']],a:['a',['T','X'],['X']]},
 r:[{id:'d15a',name:'(15a)',eq:'δ ∘ Tη′ = η′T',dom:['T'],lhs:'e2@1 d@0',rhs:'e2@0'}],
 start:[['T','X'],'a@0 e2@0'],goal:'e2@1 d@0 a@1'},
{ch:3,name:'Lifting T′: the multiplication',ref:'Proposition 4.21',stmt:'μ′ is a map of T-algebras',
 blurb:'And μ′ : T′T′X → T′X is a homomorphism between the lifted algebras.',
 hint:'Slide a past μ′, then use (15c) backwards.',
 f:{T:['C','C'],Tp:['C','C'],X:['1','C']},mon:[{...M1,laws:0},{...M2,laws:0}],g:{d:['δ',['T','Tp'],['Tp','T']],a:['a',['T','X'],['X']]},
 r:[{id:'d15c',name:'(15c)',eq:'δ ∘ Tμ′ = μ′T ∘ T′δ ∘ δT′',dom:['T','Tp','Tp'],lhs:'m2@1 d@0',rhs:'d@0 d@1 m2@0'}],
 start:[['T','Tp','Tp','X'],'d@0 d@1 a@2 m2@0'],goal:'m2@1 d@0 a@1'},

// ---------- 5 Representable functors ----------
{ch:4,name:'The hom-set bijection',ref:'Example 5.8 (20a), (20b)',stmt:'ε<sub>Y</sub> ∘ F(G(g) ∘ η<sub>X</sub>) = g',
 blurb:'An adjunction is a representable functor: maps FX → Y correspond to maps X → GY. Transpose g : FX → Y one way with η and back with ε, and you get g.',
 hint:'Slide the cap past g, then straighten.',
 f:{F:['C','D'],G:['D','C'],X:['1','C'],Y:['1','D']},adj:[A0],g:{gx:['g',['F','X'],['Y']]},
 start:[['F','X'],'u0@1 gx@2 c0@0'],goal:'gx@0'},
{ch:4,name:'Push and pop',ref:'Example 5.8 (18a)',stmt:'(h ∘ f ∘ F(k))<sup>♯</sup> = G(h) ∘ f<sup>♯</sup> ∘ k',
 blurb:'Naturality of the bijection: maps can be pushed into and popped out of a transpose. Here k : X′ → X is inside the transpose; pop it out below the unit.',
 hint:'Slide k below the cup.',
 f:{F:['C','D'],G:['D','C'],X:['1','C'],Xp:['1','C'],Y:['1','D'],Z:['1','D']},adj:[A0],g:{k:['k',['Xp'],['X']],fx:['f',['F','X'],['Y']],hx:['h',['Y'],['Z']]},
 start:[['Xp'],'u0@0 k@2 fx@1 hx@1'],goal:'k@0 u0@0 fx@1 hx@1'},
{ch:4,name:'Kan extensions: fusion',ref:'Example 5.9',stmt:'(σ)<sup>♭</sup> then γ = (γJ ∘ σ)<sup>♭</sup>',
 blurb:'Lan<sub>J</sub>F has a unit c : F ⇒ Lan·J, and every σ : F ⇒ HJ factors as β ∘ c for a unique β (written σ<sup>♭</sup>). By uniqueness, it is enough to check the two sides agree after c. Then it is two uses of the factorisation.',
 hint:'Use the factorisation of β′, then the factorisation of β backwards.',
 f:{F:['B','C'],J:['B','A'],L:['A','C'],H:['A','C'],Hp:['A','C']},
 g:{c:['c',['F'],['L','J']],b:['β',['L'],['H']],b2:['β′',['L'],['Hp'],{ln:"β'"}],s:['σ',['F'],['H','J']],gm:['γ',['H'],['Hp']]},
 r:[{id:'fac',name:'β factors σ',eq:'βJ ∘ c = σ',dom:['F'],lhs:'c@0 b@0',rhs:'s@0'},{id:'fac2',name:'β′ factors γJ ∘ σ',eq:'β′J ∘ c = γJ ∘ σ',dom:['F'],lhs:'c@0 b2@0',rhs:'s@0 gm@0'}],
 lean:{vars2:"(uniq : ∀ β₁ β₂ : L ⟶ H', (∀ x, c.app x ≫ β₁.app (J.obj x) = c.app x ≫ β₂.app (J.obj x)) → β₁ = β₂)",stmt:"β' = β ≫ γ",pre:'apply uniq\nintro x\nsimp only [NatTrans.comp_app]'},
 start:[['F'],'c@0 b2@0'],goal:'c@0 b@0 gm@0'},

// ---------- 6 Limits and colimits ----------
{ch:5,name:'Products: pairing fuses',ref:'§6.2 Binary products',stmt:'⟨f, g⟩ ∘ h = ⟨f ∘ h, g ∘ h⟩',
 blurb:'Two maps into Y × Z are equal when they agree after π₁ and after π₂. So there are two diagrams to prove, one per projection. Both use Mathlib’s products.',
 hint:'π₁ ∘ ⟨f, g⟩ = f. Use that, then the same rule for the other pairing backwards.',
 f:{X:['1','C'],Xp:['1','C'],Y:['1','C'],Z:['1','C'],P:['1','C']},
 g:{hx:['h',['Xp'],['X']],fx:['f',['X'],['Y']],gx:['g',['X'],['Z']],pr:['⟨f,g⟩',['X'],['P'],{ln:'prod.lift f g'}],pr2:['⟨fh,gh⟩',['Xp'],['P'],{ln:'prod.lift (h ≫ f) (h ≫ g)'}],p1:['π₁',['P'],['Y'],{ln:'prod.fst'}],p2:['π₂',['P'],['Z'],{ln:'prod.snd'}]},
 r:[{id:'b1',anim:{snap:{pair:'pr',proj:'p1',keep:'f',drop:'g',kg:'fx',dg:'gx'}},name:'π₁ ∘ ⟨f, g⟩ = f',eq:'Mathlib: prod.lift_fst',dom:['X'],lhs:'pr@0 p1@0',rhs:'fx@0',lean:()=>'prod.lift_fst f g'},
    {id:'b2',anim:{snap:{pair:'pr',proj:'p2',keep:'g',drop:'f',kg:'gx',dg:'fx'}},name:'π₂ ∘ ⟨f, g⟩ = g',eq:'Mathlib: prod.lift_snd',dom:['X'],lhs:'pr@0 p2@0',rhs:'gx@0',lean:()=>'prod.lift_snd f g'},
    {id:'b3',anim:{snap:{pair:'pr2',proj:'p1',keep:'fh',drop:'gh',kg:'fx',dg:'gx'}},name:'π₁ ∘ ⟨fh, gh⟩ = fh',eq:'Mathlib: prod.lift_fst',dom:['Xp'],lhs:'pr2@0 p1@0',rhs:'hx@0 fx@0',lean:()=>'prod.lift_fst (h ≫ f) (h ≫ g)'},
    {id:'b4',anim:{snap:{pair:'pr2',proj:'p2',keep:'gh',drop:'fh',kg:'gx',dg:'fx'}},name:'π₂ ∘ ⟨fh, gh⟩ = gh',eq:'Mathlib: prod.lift_snd',dom:['Xp'],lhs:'pr2@0 p2@0',rhs:'hx@0 gx@0',lean:()=>'prod.lift_snd (h ≫ f) (h ≫ g)'}],
 lean:{vars:'[HasBinaryProduct Y Z]',stmt:'h ≫ prod.lift f g = prod.lift (h ≫ f) (h ≫ g)',pre:'apply prod.hom_ext <;> simp only [Category.assoc]'},
 parts:[{t:'after π₁',start:[['Xp'],'hx@0 pr@0 p1@0'],goal:'pr2@0 p1@0'},{t:'after π₂',start:[['Xp'],'hx@0 pr@0 p2@0'],goal:'pr2@0 p2@0'}]},
{ch:5,name:'Lambek’s lemma, part 1',ref:'Example 6.3',stmt:'in ∘ ⦇T in⦈ = 1<sub>μT</sub>',
 blurb:'in : T(μT) → μT is the initial T-algebra, and ⦇a⦈ is the unique homomorphism to an algebra a. Maps out of μT that are homomorphisms from in to in are equal, and 1 is one. So it is enough to show in ∘ ⦇T in⦈ is a homomorphism.',
 hint:'⦇T in⦈ is a homomorphism: ⦇T in⦈ ∘ in = T in ∘ T⦇T in⦈.',
 f:{T:['C','C'],M:['1','C']},g:{inn:['in',['T','M'],['M'],{ln:'inn'}],k:['⦇T in⦈',['M'],['T','M'],{ln:'k'}]},
 r:[{id:'k_hom',name:'⦇T in⦈ is a homomorphism',eq:'k ∘ in = T(in) ∘ T(k)',dom:['T','M'],lhs:'inn@0 k@0',rhs:'k@1 inn@1'}],
 lean:{vars2:'(uniq : ∀ u v : M ⟶ M, inn ≫ u = T.map u ≫ inn → inn ≫ v = T.map v ≫ inn → u = v)',stmt:'k ≫ inn = 𝟙 M',pre:'apply uniq _ _ ?_ (by simp)\nsimp only [Category.assoc, Functor.map_comp]'},
 start:[['T','M'],'inn@0 k@0 inn@0'],goal:'k@1 inn@1 inn@0'},
{ch:5,name:'Lambek’s lemma, part 2',ref:'Example 6.3',stmt:'⦇T in⦈ ∘ in = 1<sub>T(μT)</sub>',
 blurb:'With part 1 in hand, the other composite is the identity too, so in is an isomorphism.',
 hint:'Use that ⦇T in⦈ is a homomorphism, then part 1 under T.',
 f:{T:['C','C'],M:['1','C']},g:{inn:['in',['T','M'],['M'],{ln:'inn'}],k:['⦇T in⦈',['M'],['T','M'],{ln:'k'}]},
 r:[{id:'k_hom',name:'⦇T in⦈ is a homomorphism',eq:'k ∘ in = T(in) ∘ T(k)',dom:['T','M'],lhs:'inn@0 k@0',rhs:'k@1 inn@1'},{id:'part1',name:'Part 1',eq:'in ∘ k = 1',dom:['M'],lhs:'k@0 inn@0',rhs:''}],
 start:[['T','M'],'inn@0 k@0'],goal:''},
{ch:5,name:'Fusion for unfolds',ref:'Example 6.4',stmt:'〖g〗 ∘ h = 〖f〗, when h is a coalgebra map f → g',
 blurb:'out : νT → T(νT) is the terminal T-coalgebra, and 〖f〗 is the unique coalgebra map into it. To show 〖g〗 ∘ h = 〖f〗, it is enough to show 〖g〗 ∘ h is a coalgebra map from f.',
 hint:'〖g〗 is a coalgebra map; so is h.',
 f:{T:['C','C'],X:['1','C'],Y:['1','C'],N:['1','C']},
 g:{out:['out',['N'],['T','N']],fx:['f',['X'],['T','X']],gx:['g',['Y'],['T','Y']],hx:['h',['X'],['Y']],uf:['〖f〗',['X'],['N'],{ln:'uf'}],ug:['〖g〗',['Y'],['N'],{ln:'ug'}]},
 r:[{id:'ug_hom',name:'〖g〗 is a coalgebra map',eq:'out ∘ 〖g〗 = T〖g〗 ∘ g',dom:['Y'],lhs:'ug@0 out@0',rhs:'gx@0 ug@1'},{id:'uf_hom',name:'〖f〗 is a coalgebra map',eq:'out ∘ 〖f〗 = T〖f〗 ∘ f',dom:['X'],lhs:'uf@0 out@0',rhs:'fx@0 uf@1'},
    {id:'h_hom',name:'h is a coalgebra map',eq:'g ∘ h = T(h) ∘ f',dom:['X'],lhs:'hx@0 gx@0',rhs:'fx@0 hx@1'}],
 lean:{vars2:'(uniq : ∀ u v : X ⟶ N, u ≫ out = f ≫ T.map u → v ≫ out = f ≫ T.map v → u = v)',stmt:'h ≫ ug = uf',pre:'apply uniq _ _ ?_ uf_hom\nsimp only [Category.assoc, Functor.map_comp]'},
 start:[['X'],'hx@0 ug@0 out@0'],goal:'fx@0 hx@1 ug@1'},

// ---------- 7 Bifunctors ----------
{ch:6,name:'Sections commute',ref:'Equation (23)',stmt:'T(f, Y′) ∘ T(X, g) = T(X′, g) ∘ T(f, Y)',
 blurb:'T : 𝒞 × 𝒟 → ℰ, curried. Fixing X gives a functor T(X, −), a string; f : X → X′ gives a bead T(f, −) on it, and g : Y → Y′ is a bead on the object string Y. They commute.',
 hint:'Slide one bead past the other.',
 cats:['C','D','E'],f:{TX:['D','E'],TXp:['D','E'],Y:['1','D'],Yp:['1','D']},
 g:{Tf:['T(f,−)',['TX'],['TXp'],{ln:'(T.map f)',decl:false}],gx:['g',['Y'],['Yp']]},
 lean:{vars0:"(T : C ⥤ D ⥤ E) (X X' : C) (f : X ⟶ X')"},
 start:[['TX','Y'],'gx@1 Tf@0'],goal:'Tf@0 gx@1'},
{ch:7-1,name:'Natural in both arguments',ref:'Equations (22a), (22b)',stmt:'α<sub>X′,Y′</sub> ∘ S(f, g) = T(f, g) ∘ α<sub>X,Y</sub>',
 blurb:'α : S ⇒ T between bifunctors. Fixing X, α<sub>X</sub> is a bead from S(X, −) to T(X, −), natural in Y as usual. Naturality in X is an extra rule, (22a).',
 hint:'Use (22a), then slide g past α.',
 cats:['C','D','E'],f:{SX:['D','E'],SXp:['D','E'],TX:['D','E'],TXp:['D','E'],Y:['1','D'],Yp:['1','D']},
 g:{Sf:['S(f,−)',['SX'],['SXp'],{ln:'(S.map f)',decl:false}],Tf:['T(f,−)',['TX'],['TXp'],{ln:'(T.map f)',decl:false}],aX:['α<sub>X</sub>',['SX'],['TX'],{ln:'(α.app X)',decl:false,n:'αₓ'}],aXp:['αₓ′',['SXp'],['TXp'],{ln:"(α.app X')",decl:false}],gx:['g',['Y'],['Yp']]},
 r:[{id:'n22a',name:'(22a) naturality in X',eq:'α<sub>X′</sub> ∘ S(f, −) = T(f, −) ∘ α<sub>X</sub>',dom:['SX'],lhs:'Sf@0 aXp@0',rhs:'aX@0 Tf@0',lean:i=>`NatTrans.congr_app (α.naturality f) ${par(i)}`,tac:'rule_hyp'}],
 lean:{vars0:"(S T : C ⥤ D ⥤ E) (α : S ⟶ T) (X X' : C) (f : X ⟶ X')"},
 start:[['SX','Y'],'gx@1 Sf@0 aXp@0'],goal:'aX@0 gx@1 Tf@0'},

// ---------- 8 Beyond the paper ----------
{ch:7,name:'Naturality of the unit',stmt:'GFβ ∘ ηK = ηK′ ∘ β',
 blurb:'The unit η is natural: a bead β : K ⇒ K′ can slide underneath a cup that sits beside its string. Move β below the cup.',
 hint:'The cup and β share no string. Pull β down.',
 f:{K:['A','C'],Kp:['A','C'],F:['C','D'],G:['D','C']},adj:[A0],g:{b:['β',['K'],['Kp']]},
 start:[['K'],'u0@0 b@2'],goal:'b@0 u0@0'},
{ch:7,name:'Comonad coassociativity',stmt:'δW ∘ δ = Wδ ∘ δ, where W = FG and δ = FηG',
 blurb:'Flip the monad around: FG is a comonad on 𝒟, and its comultiplication δ is a cup slipped between F and G. Applying δ twice, it doesn’t matter which copy of W the second cup goes into.',
 hint:'Pull the upper cup to the right.',
 f:FG,adj:[A0],start:[['F','G'],'u0@1 u0@1'],goal:'u0@1 u0@3'},
{ch:7,name:'Adjoints are unique',stmt:'θ′ ∘ θ = 1<sub>G</sub>, where θ = G′ε ∘ η′G and θ′ = Gε′ ∘ ηG′',
 blurb:'F has two right adjoints, G and G′. Composing the two comparison maps gives this double zigzag. Straighten it to show G ≅ G′.',
 hint:'Neither zigzag cancels as it stands: each one mixes a bend from F ⊣ G with one from F ⊣ G′. Reorder the bends until η′ sits right below ε′.',
 f:{F:['C','D'],G:['D','C'],Gp:['D','C']},adj:[A0,{L:'F',R:'Gp',eta:'η′',eps:'ε′'}],
 start:[['G'],'u1@0 c0@1 u0@0 c1@1'],goal:''},
{ch:7,name:'Left adjoints are unique',stmt:'φ′ ∘ φ = 1<sub>F′</sub>, where φ = ε′F ∘ F′η and φ′ = εF′ ∘ Fη′',
 blurb:'Now G has two left adjoints, F and F′. The comparison maps between them compose to this double zigzag. Straighten it.',
 hint:'Reorder the bends so that a cup sits directly below a cap from the same adjunction.',
 f:{F:['C','D'],Fp:['C','D'],G:['D','C']},adj:[A0,{L:'Fp',R:'G',eta:'η′',eps:'ε′'}],
 start:[['Fp'],'u0@1 c1@0 u1@1 c0@0'],goal:''},
{ch:7,name:'Three right adjoints',stmt:'θ<sub>G″G</sub> ∘ θ<sub>G′G″</sub> ∘ θ<sub>GG′</sub> = 1<sub>G</sub>',
 blurb:'F has three right adjoints, G, G′ and G″. Going round the triangle of comparison maps G → G′ → G″ → G gets you back where you started.',
 hint:'Work from one end: get a cup directly below a cap from the same adjunction, cancel it, and repeat.',
 f:{F:['C','D'],G:['D','C'],Gp:['D','C'],Gpp:['D','C']},adj:[A0,{L:'F',R:'Gp',eta:'η′',eps:'ε′'},{L:'F',R:'Gpp',eta:'η″',eps:'ε″'}],
 start:[['G'],'u1@0 c0@1 u2@0 c1@1 u0@0 c2@1'],goal:''},
];

// ---------- palettes ----------
const W=600,TOP=50,BOT=550,X0=20,X1=580,RC=5,N=160,BR=14;
// wire: display name, Lean name, colour
const WD={F:['F','F','#e4572e'],G:['G','G','#127c8a'],Fp:['F′',"F'",'#d99a14'],Gp:['G′',"G'",'#3d4fd6'],Fpp:['F″',"F''",'#6f8f1f'],Gpp:['G″',"G''",'#8b4fa8'],
 H:['H','H','#c2367a'],Hp:['H′',"H'",'#7a3fbf'],K:['K','K','#2f8f46'],Kp:['K′',"K'",'#8a5a2b'],J:['J','J','#8a5a2b'],L:['Lan F','L','#b8452e'],
 T:['T','T','#127c8a'],Tp:['T′',"T'",'#e4572e'],Tpp:['T″',"T''",'#8b4fa8'],
 F1:['F₁','F1','#e4572e'],G1:['G₁','G1','#127c8a'],F2:['F₂','F2','#d99a14'],G2:['G₂','G2','#3d4fd6'],F3:['F₃','F3','#6f8f1f'],G3:['G₃','G3','#8b4fa8'],F4:['F₄','F4','#c2367a'],G4:['G₄','G4','#2f8f46'],
 SX:['S(X,−)','(S.obj X)','#e4572e'],SXp:['S(X′,−)',"(S.obj X')",'#d99a14'],TX:['T(X,−)','(T.obj X)','#127c8a'],TXp:['T(X′,−)',"(T.obj X')",'#3d4fd6'],
 X:['X','X','#4a4458'],Xp:['X′',"X'",'#6b5b95'],Y:['Y','Y','#6b5b95'],Yp:['Y′',"Y'",'#88664d'],Z:['Z','Z','#88664d'],W:['W','W','#55707a'],
 M:['μT','M','#4a4458'],N:['νT','N','#4a4458'],P:['Y×Z','(Y ⨯ Z)','#4a4458']};
// category: display name, Lean name, colour
const CD={A:['𝒜','A','#fff0b8'],B:['ℬ','B','#d4f1ee'],C:['𝒞','C','#d3e3ff'],D:['𝒟','D','#ffdccf'],E:['ℰ','E','#e8deff'],
 Cp:['𝒞′',"C'",'#e2f3c9'],Dp:['𝒟′',"D'",'#ffe3f0'],C1:['𝒞₁','C1','#d3e3ff'],C2:['𝒞₂','C2','#e2f3c9'],D1:['𝒟₁','D1','#ffdccf'],D2:['𝒟₂','D2','#ffe3f0'],
 E1:['ℰ₁','E1','#e8deff'],E2:['ℰ₂','E2','#fff0b8'],'1':['','1','#f4f1ec']};
const BPAL=['#c2367a','#2f6fd6','#2f8f46','#d99a14','#7a3fbf','#b8452e','#127c8a','#6f8f1f'];
const AN=['adj',"adj'","adj''","adj'''"];

// ---------- levels: compile the spec ----------
const lay=s=>(s||'').trim()?s.trim().split(/\s+/).map(t=>{const i=t.lastIndexOf('@');return{g:t.slice(0,i),p:+t.slice(i+1)}}):[];
function prep(lv){
  if(lv.GEN)return;
  lv.f=lv.f||{};lv.WI={};
  for(const l in lv.f){const d=WD[l]||[l,l,'#888'],f=lv.f[l];lv.WI[l]={n:d[0],ln:d[1],col:d[2],dom:f[0],cod:f[1],obj:f[0]==='1'}}
  const G={},R=[];let bi=0;
  const gen=(id,o)=>{G[id]=o;if(!o.shape&&!o.col)o.col=BPAL[bi++%BPAL.length];const last=a=>a.length&&lv.WI[a[a.length-1]]?.obj;o.obj=!!(last(o.ins)||last(o.outs));o.ln=o.ln||o.n};
  (lv.adj||[]).forEach((a,k)=>{const ln=a.ln||AN[k];a.ln=ln;
    gen('u'+k,{n:a.eta,ins:[],outs:[a.R,a.L],shape:'cup',app:`${ln}.unit.app`,natL:`${ln}.unit_naturality`,decl:false,adj:k});
    gen('c'+k,{n:a.eps,ins:[a.L,a.R],outs:[],shape:'cap',app:`${ln}.counit.app`,natL:`${ln}.counit_naturality`,decl:false,adj:k});
    R.push({id:`tri${k}a`,name:'Triangle identity',eq:`${a.eps}${lv.WI[a.L].n} ∘ ${lv.WI[a.L].n}${a.eta} = 1`,dom:[a.L],lhs:lay(`u${k}@1 c${k}@0`),rhs:[],tac:'rule_triangle',lean:i=>`${ln}.left_triangle_components ${par(i)}`,dir:'fwd'});
    R.push({id:`tri${k}b`,name:'Triangle identity',eq:`${lv.WI[a.R].n}${a.eps} ∘ ${a.eta}${lv.WI[a.R].n} = 1`,dom:[a.R],lhs:lay(`u${k}@0 c${k}@1`),rhs:[],tac:'rule_triangle',lean:i=>`${ln}.right_triangle_components ${par(i)}`,dir:'fwd'})});
  (lv.mon||[]).forEach(M=>{const T=M.T,s=M.sfx||'',en=M.en||'η',mn=M.mn||'μ';
    gen(M.e,{n:en,ins:[],outs:[T],ln:M.eln||'η'});gen(M.m,{n:mn,ins:[T,T],outs:[T],ln:M.mln||'μ'});
    if(M.laws!==0){R.push({id:'unitL'+s,name:'Unit law',eq:`${mn} ∘ ${en}${lv.WI[T].n} = 1`,dom:[T],lhs:lay(`${M.e}@0 ${M.m}@0`),rhs:[],hyp:1});
      R.push({id:'unitR'+s,name:'Unit law',eq:`${mn} ∘ ${lv.WI[T].n}${en} = 1`,dom:[T],lhs:lay(`${M.e}@1 ${M.m}@0`),rhs:[],hyp:1});
      R.push({id:'assoc'+s,name:'Associativity',eq:`${mn} ∘ ${lv.WI[T].n}${mn} = ${mn} ∘ ${mn}${lv.WI[T].n}`,dom:[T,T,T],lhs:lay(`${M.m}@1 ${M.m}@0`),rhs:lay(`${M.m}@0 ${M.m}@0`),hyp:1})}});
  for(const id in lv.g||{}){const[n,ins,outs,o]=lv.g[id];gen(id,{n,ins,outs,...(o||{}),n:(o&&o.n)||n})}
  (lv.mates||[]).forEach(([a,i,j])=>{const A=lv.adj[i],B=lv.adj[j],g=G[a];
    gen(a+'_',{n:g.n+'*',ins:[B.R],outs:[A.R],ln:`(Zigzag.mate ${A.ln} ${B.ln} ${g.ln})`,decl:false,base:a,col:g.col});G[a].base=a;
    R.push({id:'matecup_'+a,name:'Mate',eq:`${g.n} turns the corner of a cup and becomes ${g.n}*`,dom:[],cat:lv.f[A.L][0],lhs:lay(`u${i}@0 ${a}@1`),rhs:lay(`u${j}@0 ${a}_@0`),tac:'rule_mate',lean:x=>`Zigzag.mate_cup ${A.ln} ${B.ln} ${g.ln} ${par(x)}`});
    R.push({id:'matecap_'+a,name:'Mate',eq:`${g.n} turns the corner of a cap and becomes ${g.n}*`,dom:[A.L,B.R],lhs:lay(`${a}@0 c${j}@0`),rhs:lay(`${a}_@1 c${i}@0`),tac:'rule_mate',lean:x=>`Zigzag.mate_cap ${A.ln} ${B.ln} ${g.ln} ${par(x)}`})});
  (lv.r||[]).forEach(r=>R.push({...r,lhs:lay(r.lhs),rhs:lay(r.rhs),hyp:r.lean?0:1}));
  R.forEach(r=>{r.tac=r.tac||(r.hyp?'rule_hyp':'rule_axiom');if(/^(unit|assoc)/.test(r.id))r.tac='rule_axiom';const last=r.dom[r.dom.length-1];r.obj=!!(last&&lv.WI[last].obj)});
  lv.GEN=G;lv.RULES=R;
  const ps=lv.parts||[{start:lv.start,goal:lv.goal}];
  lv.P=ps.map(p=>({t:p.t,start:{bottom:p.start[0],layers:lay(p.start[1])},goal:{bottom:p.start[0],layers:lay(p.goal)}}));
}
const GN=id=>lv.GEN[id];

// ---------- the term: typing and rules ----------
let lv,li=0,UID=0;
function typecheck(S){let w=S.bottom.slice();const out=[w.slice()];for(const L of S.layers){const g=GN(L.g);if(!g)return null;const ni=g.ins.length;if(L.p<0||L.p+ni>w.length)return null;for(let j=0;j<ni;j++)if(w[L.p+j]!==g.ins[j])return null;w.splice(L.p,ni,...g.outs);out.push(w.slice())}return out}
const key=S=>JSON.stringify(S.layers.map(L=>[L.g,L.p]));
const wn=l=>lv.WI[l]?.n||l;
function moves(S){
  const M=[],X=S.layers,ty=typecheck(S),n=X.length;
  const mk=(layers,rule,eq,i,lean,cons,kind,band,r)=>{const S2={bottom:S.bottom,layers};if(typecheck(S2))M.push({S2,rule,eq,i,lean,cons,kind,band,r})};
  for(let i=0;i<n-1;i++){const A=X[i],B=X[i+1],gA=GN(A.g),gB=GN(B.g),w=ty[i],w1=ty[i+1];
    const iA=gA.ins.length,oA=gA.outs.length,iB=gB.ins.length,oB=gB.outs.length;
    if(iA+oA===0&&iB+oB===0&&A.p===B.p){if(lv.eh){const L=X.slice();L[i]={...B};L[i+1]={...A};mk(L,'Eckmann–Hilton',`${gA.n} and ${gB.n} trade places`,i,`rule_eh ${lift(w.slice(0,A.p),`Zigzag.eckmann_hilton ${gA.ln} ${gB.ln} ${par(lobj(w,A.p))}`)}`,[A.u,B.u],'swap')}continue}
    let nA,nB,ctx,core;
    if(B.p+iB<=A.p){nB={...B};nA={...A,p:A.p+oB-iB};ctx=w.slice(0,B.p);core=`${natOf(gB)} (${lterm(w,A,B.p+iB)})`}
    else if(B.p>=A.p+oA){nA={...A};nB={...B,p:B.p-(oA-iA)};ctx=w.slice(0,A.p);core=`${natOf(gA)} (${lterm(w1,B,A.p+oA)})`}
    else continue;
    const L=X.slice();L[i]=nB;L[i+1]=nA;mk(L,'Interchange',`${gA.n} and ${gB.n} swap heights`,i,`rule_interchange ${lift(ctx,core)}`,[A.u,B.u],'swap')}
  for(const r of lv.RULES)for(const back of[false,true]){
    const P=back?r.rhs:r.lhs,Q=back?r.lhs:r.rhs;
    if(back&&r.dir==='fwd'&&P.length)continue;
    const name=r.name+(back?' (reversed)':''),lean=(w,o)=>`${r.tac} ${lift(w.slice(0,o),r.lean?r.lean(lobj(w,o+r.dom.length)):r.obj?r.id:`${r.id} ${par(lobj(w,o+r.dom.length))}`)}`;
    if(P.length){for(let i=0;i+P.length<=n;i++){const o=X[i].p-P[0].p;if(o<0)continue;let ok=true;for(let j=0;j<P.length;j++)if(X[i+j].g!==P[j].g||X[i+j].p!==P[j].p+o){ok=false;break}
        const w=ty[i];if(!ok||!r.dom.every((d,j)=>w[o+j]===d))continue;
        const old=X.slice(i,i+P.length),nl=Q.map(q=>({g:q.g,p:q.p+o}));reuse(nl,old);
        mk([...X.slice(0,i),...nl,...X.slice(i+P.length)],name,r.eq,i,lean(w,o),old.map(l=>l.u),'rule',{lo:i,kL:P.length,kR:Q.length,o,nd:r.dom.length},r)}}
    else if(back&&r.dom.length&&(lv.insert||[]).includes(r.id)){for(let i=0;i<=n;i++){const w=ty[i];for(let o=0;o+r.dom.length<=w.length;o++){if(!r.dom.every((d,j)=>w[o+j]===d))continue;
        const nl=Q.map(q=>({g:q.g,p:q.p+o}));reuse(nl,[]);mk([...X.slice(0,i),...nl,...X.slice(i)],r.name+' (insert a zigzag)',r.eq,i,lean(w,o),[],'ins',{lo:i,kL:0,kR:Q.length,o,nd:r.dom.length},r)}}}}
  for(let i=0;i<n-1;i++){const A=X[i],B=X[i+1],gA=GN(A.g),gB=GN(B.g);
    if(gA.shape==='cup'&&gB.shape==='cap'&&(B.p===A.p-1||B.p===A.p+1)&&gA.adj!==gB.adj)M.push({blocked:true,rule:'Triangle identity',eq:`${gA.n} and ${gB.n} come from different adjunctions, so they don’t cancel`,i})}
  return M;
}
function reuse(nl,old){const used=new Set();nl.forEach(l=>{const g=GN(l.g);const k=old.findIndex((o,j)=>!used.has(j)&&(o.g===l.g||(g.base&&GN(o.g).base===g.base)));if(k>=0){used.add(k);l.u=old[k].u}else l.u=++UID})}

// ---------- Lean: every state is a morphism, every move a rewrite ----------
function par(t){t=String(t);if(!/\s/.test(t))return t;if(t[0]==='('){let d=0;for(let i=0;i<t.length;i++){if(t[i]==='(')d++;else if(t[i]===')'){d--;if(d===0&&i<t.length-1)return`(${t})`}}if(d===0)return t}return`(${t})`}
function lobj(w,k){let t=null;for(let j=w.length-1;j>=k;j--){const d=lv.WI[w[j]];t=d.obj?d.ln:`${d.ln}.obj ${par(t??'x')}`}return t??'x'}
function gen(w,L){const g=GN(L.g);if(g.obj)return par(g.ln);return`${g.app||par(g.ln)+'.app'} ${par(lobj(w,L.p+g.ins.length))}`}
function lterm(w,L,from){let t=gen(w,L);for(let j=L.p-1;j>=(from||0);j--)t=`${lv.WI[w[j]].ln}.map ${par(t)}`;return t}
const natOf=g=>g.natL||`${par(g.ln)}.naturality`;
function lift(ctx,core){let t=core;for(let j=ctx.length-1;j>=0;j--)t=`${lv.WI[ctx[j]].ln}.congr_map (${t})`;return t}
function leanDiagram(S){const ty=typecheck(S);return S.layers.length?S.layers.map((L,i)=>lterm(ty[i],L)).join(' ≫ '):`𝟙 ${par(lobj(S.bottom,0))}`}
const isId=s=>/^[^\s().]+$/.test(s);
function baseCat(){const b=lv.P[0].start.bottom;return b.length?lv.WI[b[b.length-1]].dom:lv.base}
function gcat(g){if(g.cat)return g.cat;const a=g.ins.length?g.ins:g.outs;return lv.WI[a[a.length-1]].dom}
function comp(list,g){return list.length?list.slice().reverse().map(l=>lv.WI[l].ln).join(' ⋙ '):`𝟭 ${CD[gcat(g)][1]}`}
function gtype(g){return g.obj?`${lobj(g.ins,0)} ⟶ ${lobj(g.outs,0)}`:`${comp(g.ins,g)} ⟶ ${comp(g.outs,g)}`}
function rstmt(r){const D=l=>leanDiagram({bottom:r.dom,layers:l}),e=`${D(r.lhs)} = ${D(r.rhs)}`;if(r.obj)return e;const c=r.cat||lv.WI[r.dom[r.dom.length-1]].dom;return`∀ x : ${CD[c][1]}, ${e}`}
function leanSig(){
  const cats=[],addC=c=>{if(c&&c!=='1'&&CD[c]&&!cats.includes(c))cats.push(c)};
  (lv.cats||[]).forEach(addC);for(const l in lv.f){addC(lv.f[l][1]);addC(lv.f[l][0])}addC(lv.base);
  const o=[`{${cats.map(c=>CD[c][1]).join(' ')} : Type*} ${cats.map(c=>`[Category ${CD[c][1]}]`).join(' ')}`],L=lv.lean||{};
  if(L.vars0)o.push(L.vars0);
  for(const l in lv.f){const d=lv.WI[l];if(!d.obj&&isId(d.ln))o.push(`(${d.ln} : ${CD[d.dom][1]} ⥤ ${CD[d.cod][1]})`)}
  for(const l in lv.f){const d=lv.WI[l];if(d.obj&&isId(d.ln))o.push(`(${d.ln} : ${CD[d.cod][1]})`)}
  (lv.adj||[]).forEach(a=>o.push(`(${a.ln} : ${lv.WI[a.L].ln} ⊣ ${lv.WI[a.R].ln})`));
  if(L.vars)o.push(L.vars);
  for(const id in lv.GEN){const g=lv.GEN[id];if(g.decl===false||!isId(g.ln))continue;o.push(`(${g.ln} : ${gtype(g)})`)}
  for(const r of lv.RULES)if(r.hyp)o.push(`(${r.id} : ${rstmt(r)})`);
  if(L.vars2)o.push(L.vars2);
  if(lv.P.some(p=>{const b=p.start.bottom;return!b.length||!lv.WI[b[b.length-1]].obj}))o.push(`(x : ${CD[baseCat()][1]})`);
  return o.join(' ')}
const tname=(l,i)=>`ch${l.ch+1}_${levelNo(i)}_`+l.name.toLowerCase().normalize('NFKD').replace(/[^a-z0-9]+/g,'_').replace(/^_|_$/g,'');
function levelNo(i){const c=LV[i].ch;return LV.slice(0,i).filter(l=>l.ch===c).length+1}
function calcLines(P,hist,cur,done,ind){const o=[],sp=' '.repeat(ind);
  if(!hist.length){o.push(`${sp}sorry -- make a move in the game to start this proof`);return o}
  o.push(`${sp}calc ${leanDiagram(P.start)}`);hist.forEach(h=>o.push(`${sp}  _ = ${leanDiagram(h.S2)} := by -- ${h.rule}`,`${sp}    ${h.lean}`));
  if(!done)o.push(`${sp}  _ = ${leanDiagram(P.goal)} := by sorry -- not finished yet`);return o}
function leanProof(hs,cur,pk){const L=lv.lean||{},o=['import ZigzagLean.Kernel','open CategoryTheory Limits Zigzag','',`theorem ${tname(lv,li)} ${leanSig()} :`,
  `    ${L.stmt||leanDiagram(lv.P[0].start)+' =\n    '+leanDiagram(lv.P[0].goal)} := by`];
  if(L.pre)L.pre.split('\n').forEach(x=>o.push('  '+x));
  lv.P.forEach((P,k)=>{const h=hs[k]||[],done=k<pk||(k===pk&&cur&&key(cur)===key(P.goal));
    const lines=calcLines(P,h,cur,done,lv.P.length>1?4:2);if(lv.P.length>1)lines[0]='  · '+lines[0].trimStart();o.push(...lines)});
  return o.join('\n')}

// ---------- layout: term -> picture ----------
const isCut=e=>/^[BT]\d/.test(e);
function gapCat(w,g){if(!w.length)return baseCat();return g===0?lv.WI[w[0]].cod:lv.WI[w[g-1]].dom}
function layout(S,band){
  const ty=typecheck(S),n=S.layers.length,sp=(BOT-TOP)/(n+1),Y=i=>BOT-(i+1)*sp,cc=Math.min(24,sp*0.4);
  const strands=[],mk=(lab,bot)=>{const s={segs:[{lab,y0:0}],bot,sl:[],top:null};strands.push(s);return s};
  let w=S.bottom.map((lab,k)=>mk(lab,{t:'b',k}));const slw=[w.slice()],nodes=[],bends=[];
  S.layers.forEach((L,i)=>{const y=Y(i),g=GN(L.g),ni=g.ins.length,no=g.outs.length;
    if(g.shape==='cup'){const e={k:'cup',y,g:L.g,u:L.u,li:i};e.l=mk(g.outs[0],{t:'e',e});e.r=mk(g.outs[1],{t:'e',e});w.splice(L.p,0,e.l,e.r);bends.push(e)}
    else if(g.shape==='cap'){const e={k:'cap',y,g:L.g,u:L.u,li:i,l:w[L.p],r:w[L.p+1]};e.l.top={t:'e',e};e.r.top={t:'e',e};w.splice(L.p,2);bends.push(e)}
    else if(ni===1&&no===1){const s=w[L.p];s.segs.push({lab:g.outs[0],y0:y});nodes.push({u:L.u,g:L.g,y,thru:s,li:i})}
    else{const nd={u:L.u,g:L.g,y,li:i,ins:w.slice(L.p,L.p+ni)};nd.ins.forEach((s,j)=>s.top={t:'n',nd,j});nd.outs=g.outs.map((lab,j)=>mk(lab,{t:'n',nd,j}));
      if(!ni&&!no)nd.gap=[w[L.p-1]||null,w[L.p]||null];w.splice(L.p,ni,...nd.outs);nodes.push(nd)}
    slw.push(w.slice())});
  w.forEach((s,k)=>s.top={t:'t',k});
  slw.forEach(ws=>{const m=ws.length,gp=m>1?Math.min(95,470/(m-1)):0;ws.forEach((s,k)=>s.sl.push(300+(k-(m-1)/2)*gp))});
  strands.forEach(s=>s.x=s.sl.reduce((a,b)=>a+b,0)/s.sl.length);
  for(let it=0;it<80;it++)slw.forEach(ws=>{for(let k=0;k<ws.length-1;k++){const a=ws[k],b=ws[k+1],d=b.x-a.x;if(d<50){const f=(50-d)/2;a.x-=f;b.x+=f}}});
  strands.forEach(s=>s.x=Math.max(X0+24,Math.min(X1-24,s.x)));
  nodes.forEach(nd=>{if(nd.thru){nd.x=nd.thru.x;return}const ss=[...nd.ins,...nd.outs];if(ss.length)nd.x=ss.reduce((a,s)=>a+s.x,0)/ss.length;else{const[l,r]=nd.gap;nd.x=((l?l.x:X0+10)+(r?r.x:X1-10))/2}});
  const H=e=>Math.min(26,sp*0.42,Math.abs(e.r.x-e.l.x)/2);
  strands.forEach(s=>{s.yb=s.bot.t==='b'?BOT:s.bot.t==='e'?s.bot.e.y-H(s.bot.e):s.bot.nd.y-cc;s.yt=s.top.t==='t'?TOP:s.top.t==='e'?s.top.e.y+H(s.top.e):s.top.nd.y+cc;s.segs[0].y0=s.yb});
  const yE=k=>n===0?(BOT+TOP)/2:k===0?(BOT+Y(0))/2:k===n?(Y(n-1)+TOP)/2:(Y(k-1)+Y(k))/2;let bd=null;const pends={};
  if(band){const lo=band.lo,hi=lo+band.k,nc=slw[hi].length-(slw[lo].length-band.nd);bd={lo,hi,nd:band.nd,nc,yb:yE(lo),yt:yE(hi),cuts:{}};
    for(let j=0;j<band.nd;j++){const s=slw[lo][band.o+j];(s.cuts=s.cuts||[]).push({y:bd.yb,id:'B'+j,ord:0});bd.cuts['B'+j]={x:s.x,y:bd.yb}}
    for(let j=0;j<nc;j++){const s=slw[hi][band.o+j];(s.cuts=s.cuts||[]).push({y:bd.yt,id:'T'+j,ord:1});bd.cuts['T'+j]={x:s.x,y:bd.yt}}}
  const labAt=(s,y)=>{let l=s.segs[0].lab;for(const g of s.segs)if(y<=g.y0+0.01)l=g.lab;return l};
  const ropes={},seen=new Set(),ends={};
  const pts=(s,up,out)=>{const a=up?s.yb:s.yt,b=up?s.yt:s.yb,m=Math.max(2,Math.ceil(Math.abs(b-a)/5));
    const cs=(s.cuts||[]).slice().sort((p,q)=>up?(q.y-p.y)||(p.ord-q.ord):(p.y-q.y)||(q.ord-p.ord));let ci=0;const cut=c=>out.push({x:s.x,y:c.y,l:labAt(s,c.y),cut:c.id});
    for(let j=0;j<=m;j++){const y=a+(b-a)*j/m;while(ci<cs.length&&(up?cs[ci].y>=y:cs[ci].y<=y))cut(cs[ci++]);out.push({x:s.x,y,l:labAt(s,y)})}while(ci<cs.length)cut(cs[ci++])};
  const arc=(e,from,out)=>{const h=H(e),cup=e.k==='cup',ya=cup?e.y-h:e.y+h,yc=cup?e.y+h*0.33:e.y-h*0.33,to=from===e.l?e.r:e.l,x0=from.x,x1=to.x;
    for(let j=1;j<16;j++){const t=j/16,u=1-t,x=u*u*u*x0+3*u*u*t*x0+3*u*t*t*x1+t*t*t*x1,y=u*u*u*ya+3*u*u*t*yc+3*u*t*t*yc+t*t*t*ya;out.push({x,y,l:t<.5?labAt(from,ya):labAt(to,ya)})}return to};
  const toNode=(s,end,out)=>{const nd=end.nd,top=end===s.top,y0=top?s.yt:s.yb,l=labAt(s,y0);for(let j=1;j<=10;j++){const t=j/10,u=1-t;out.push({x:u*u*s.x+2*u*t*s.x+t*t*nd.x,y:u*u*y0+2*u*t*nd.y+t*t*nd.y,l})}};
  const ek=(s,end)=>end.t==='b'?'b'+end.k:end.t==='t'?'t'+end.k:end.nd.u+(end===s.top?'i':'o')+end.j;
  const walk=(s,up,out)=>{for(let g=0;g<200;g++){seen.add(s);pts(s,up,out);const end=up?s.top:s.bot;if(end.t==='e'){s=arc(end.e,s,out);up=!up;continue}if(end.t==='n')toNode(s,end,out);return{s,end}}};
  const starts=[];strands.forEach(s=>{if(s.bot.t!=='e')starts.push({s,up:true});if(s.top.t!=='e')starts.push({s,up:false})});
  for(const st of starts){if(seen.has(st.s))continue;const out=[],e0=st.up?st.s.bot:st.s.top;if(e0.t==='n'){const tmp=[];toNode(st.s,e0,tmp);out.push(...tmp.reverse())}
    const r=walk(st.s,st.up,out),k1=ek(st.s,e0),k2=ek(r.s,r.end);
    if(!bd){ropes[k1<k2?k1:k2]=resampleR(k1<k2?out:out.reverse());continue}
    const es=[k1],pcs=[[]];for(const q of out){pcs[pcs.length-1].push(q);if(q.cut){es.push(q.cut);pcs.push([q])}}es.push(k2);
    pcs.forEach((pc,j)=>{let a=es[j],b=es[j+1];if(pc.length<2)pc=[pc[0],pc[0]];if(a>b){[a,b]=[b,a];pc=pc.slice().reverse()}ropes[a+'|'+b]=resampleR(pc);pends[a+'|'+b]=[a,b]})}
  strands.forEach(s=>{if(s.bot.t==='b')ends['b'+s.bot.k]={x:s.x,y:BOT+20,l:s.segs[0].lab};if(s.top.t==='t')ends['t'+s.top.k]={x:s.x,y:TOP-18,l:s.segs[s.segs.length-1].lab}});
  const inB=li=>!!bd&&li>=bd.lo&&li<bd.hi;
  const N2={};nodes.forEach(nd=>N2[nd.u]={x:nd.x,y:nd.y,g:nd.g,thru:!!nd.thru});
  const B2=bends.map(e=>({x:(e.l.x+e.r.x)/2,y:e.k==='cup'?e.y+18:e.y-18,t:GN(e.g).n,u:e.u,k:e.k,ax:(e.l.x+e.r.x)/2,ay:e.y,pat:inB(e.li)}));
  const seeds=[];for(let k=0;k<=n;k++){const y=n===0?(BOT+TOP)/2:k===0?(BOT+Y(0))/2:k===n?(Y(n-1)+TOP)/2:(Y(k-1)+Y(k))/2,xs=slw[k].map(s=>s.x),m=xs.length,wk=ty[k];
    for(let g=0;g<=m;g++){const x=m===0?300:g===0?(X0+xs[0])/2:g===m?(xs[m-1]+X1)/2:(xs[g-1]+xs[g])/2;seeds.push({x,y,c:gapCat(wk,g),k,g})}}
  if(!bd)return{ropes,nodes:N2,bends:B2,ends,seeds};
  const pat=new Set(nodes.filter(nd=>inB(nd.li)).map(nd=>nd.u)),inner=new Set(),pe=e=>/^\d/.test(e)&&pat.has(parseInt(e));
  for(const k in pends){const[a,b]=pends[k],ym=ropes[k][N>>1].y;if(pe(a)||pe(b)||(isCut(a)&&isCut(b)&&ym>=bd.yt-1&&ym<=bd.yb+1))inner.add(k)}
  const near=(x,y)=>{let bk=null,bi=0,d2=1e9;for(const k in ropes)ropes[k].forEach((p,i)=>{const d=(p.x-x)**2+(p.y-y)**2;if(d<d2){d2=d;bk=k;bi=i}});return[bk,bi]};
  for(const u in N2){const q=N2[u];if(q.thru)[q.pk,q.pi]=near(q.x,q.y)}
  B2.forEach(e=>{[e.pk,e.pi]=near(e.ax,e.ay)});
  return{ropes,nodes:N2,bends:B2,ends,seeds,bd,pends,inner,pat};
}
function resampleR(p){const s=[0];for(let i=1;i<p.length;i++)s.push(s[i-1]+Math.hypot(p[i].x-p[i-1].x,p[i].y-p[i-1].y));const L=s[s.length-1]||1,o=[];let j=0;for(let k=0;k<N;k++){const t=L*k/(N-1);while(j<p.length-2&&s[j+1]<t)j++;const sp=(s[j+1]-s[j])||1,u=Math.min(1,Math.max(0,(t-s[j])/sp));o.push({x:p[j].x+(p[j+1].x-p[j].x)*u,y:p[j].y+(p[j+1].y-p[j].y)*u,l:u<.5?p[j].l:p[j+1].l})}return o}
function lerpL(A,B,t){if(!B||t<=0)return A;if(t>=1)return B;const ropes={},ral={},nodes={},nal={},ends={};
  for(const k in A.ropes){const a=A.ropes[k],b=B.ropes[k];if(b)ropes[k]=a.map((p,i)=>({x:p.x+(b[i].x-p.x)*t,y:p.y+(b[i].y-p.y)*t,l:t<.5?p.l:b[i].l}));else{ropes[k]=a;ral[k]=1-t}}
  for(const k in B.ropes)if(!A.ropes[k]){ropes['+'+k]=B.ropes[k];ral['+'+k]=t}
  for(const u in A.nodes){const a=A.nodes[u],b=B.nodes[u];if(b)nodes[u]={x:a.x+(b.x-a.x)*t,y:a.y+(b.y-a.y)*t,g:t<.5?a.g:b.g};else{nodes[u]=a;nal[u]=1-t}}
  for(const u in B.nodes)if(!A.nodes[u]){nodes[u]=B.nodes[u];nal[u]=t}
  for(const k in A.ends){const a=A.ends[k],b=B.ends[k]||a;ends[k]={x:a.x+(b.x-a.x)*t,y:a.y,l:a.l}}
  return{ropes,ral,nodes,nal,ends,seeds:t<.5?A.seeds:B.seeds,bends:t<.5?A.bends.map(b=>({...b,al:1-2*t})):B.bends.map(b=>({...b,al:2*t-1}))}}

// ---------- motion: every rewrite is a movement of the strings ----------
// A rule rewrites one band of layers. Outside the band the strings only stretch. Inside it there are two kinds of motion.
// Direct: the band holds whole strings with beads on them, the same strings before and after. They morph into each other,
// beads slide along, and a doubled-back zigzag is pulled taut.
// Through a junction: everything in the band slides into one point C and the new contents slide out of it. Stubs
// (η, a lone unit) retract into the node they feed first, and if one node is in both sides it carries C, so the other
// nodes slide into it and out again.
const sm=t=>t<=0?0:t>=1?1:t*t*(3-2*t),lp=(a,b,t)=>a+(b-a)*t,lP=(a,b,t)=>({x:lp(a.x,b.x,t),y:lp(a.y,b.y,t)}),eu=e=>parseInt(e);
function at(P,f){const i=Math.max(0,Math.min(N-1,f)),a=Math.floor(i),b=Math.min(N-1,a+1),u=i-a;return{x:lp(P[a].x,P[b].x,u),y:lp(P[a].y,P[b].y,u)}}
function pw(anc,i){if(i<=anc[0][0])return anc[0][1];for(let j=1;j<anc.length;j++)if(i<=anc[j][0]){const[a,p]=anc[j-1],[b,q]=anc[j],u=b>a?(i-a)/(b-a):1;return{x:lp(p.x,q.x,u),y:lp(p.y,q.y,u)}}return anc[anc.length-1][1]}
function animPrep(m){if(m.A)return;const b=m.band;m.A=layout(S,{lo:b.lo,k:b.kL,o:b.o,nd:b.nd});m.B=layout(m.S2,{lo:b.lo,k:b.kR,o:b.o,nd:b.nd});
  const A=m.A,B=m.B,ks=L=>[...L.inner].sort().join(';'),pf=L=>[...L.inner].every(k=>L.pends[k].every(isCut))&&[...L.pat].every(u=>L.nodes[u].thru);
  m.direct=ks(A)===ks(B)&&pf(A)&&pf(B);
  const stubs=L=>{const st=new Map();for(const u of L.pat){const q=L.nodes[u],g=GN(q.g);if(q.thru||g.ins.length+g.outs.length!==1)continue;
      for(const k of L.inner){const[a,c]=L.pends[k],o=!isCut(a)&&eu(a)===u?c:!isCut(c)&&eu(c)===u?a:null;if(o&&!isCut(o)&&L.pat.has(eu(o))&&eu(o)!==u)st.set(u,{v:eu(o),k})}}
    [...st].filter(([u,s])=>st.has(s.v)).map(x=>x[0]).forEach(u=>st.delete(u));return st};
  A.st=stubs(A);B.st=stubs(B);
  const ns=L=>[...L.pat].filter(u=>!L.st.has(u)),ar=u=>{const g=GN(A.nodes[u].g);return g.ins.length+g.outs.length};
  const both=ns(A).filter(u=>B.pat.has(u)&&!B.st.has(u)).sort((u,v)=>ar(v)-ar(u)||A.nodes[u].y-A.nodes[v].y);m.hub=both.length?both[0]:null;
  const cen=L=>{const ps=ns(L).length?ns(L).map(u=>L.nodes[u]):Object.values(L.bd.cuts);if(!ps.length)return{x:300,y:(L.bd.yb+L.bd.yt)/2};return{x:ps.reduce((a,p)=>a+p.x,0)/ps.length,y:ps.reduce((a,p)=>a+p.y,0)/ps.length}};
  m.cA=cen(A);m.cB=cen(B);m.smid=m.hub!=null?0.4:(ns(A).length&&ns(B).length)?0.3:0;
  if(m.direct){m.J={};for(const k of A.inner)m.J[k]=jointMap(A,B,k);
    const ua=[...A.pat].filter(u=>!B.pat.has(u)),ub=[...B.pat].filter(u=>!A.pat.has(u)),pairs=[];
    const lcs=(a,b)=>{let best=0;for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){let k=0;while(i+k<a.length&&a[i+k]===b[j+k])k++;best=Math.max(best,k)}return best};
    const sc=[];ua.forEach(u=>ub.forEach(v=>{if(A.nodes[u].pk===B.nodes[v].pk){const s=lcs(GN(A.nodes[u].g).n,GN(B.nodes[v].g).n);if(s>0)sc.push([s,u,v])}}));
    sc.sort((a,b)=>b[0]-a[0]);const du=new Set(),dv=new Set();for(const[,u,v]of sc)if(!du.has(u)&&!dv.has(v)){du.add(u);dv.add(v);pairs.push([u,v])}
    [...A.pat].filter(u=>B.pat.has(u)&&A.nodes[u].pk===B.nodes[u].pk).forEach(u=>pairs.push([u,u]));
    m.pairs=pairs;m.loneA=[...A.pat].filter(u=>!pairs.some(p=>p[0]===u));m.loneB=[...B.pat].filter(v=>!pairs.some(p=>p[1]===v))}}
// How points of one string before correspond to points after. Bends pair up; a zigzag that disappears shrinks to one point.
function jointMap(A,B,k){const ix=L=>L.bends.filter(e=>e.pat&&e.pk===k).map(e=>e.pi).sort((a,b)=>a-b),ba=ix(A),bb=ix(B),an=[[0,0]];
  if(ba.length===bb.length)ba.forEach((a,i)=>an.push([a,bb[i]]));
  else if(!bb.length&&ba.length===2){const[a1,a2]=ba,s=a1/((a1+(N-1-a2))||1)*(N-1);an.push([a1,s],[a2,s])}
  else if(!ba.length&&bb.length===2){const[b1,b2]=bb,s=b1/((b1+(N-1-b2))||1)*(N-1);an.push([s,b1],[s,b2])}
  const zz=!bb.length&&ba.length===2?'A':!ba.length&&bb.length===2?'B':null;
  an.push([N-1,N-1]);const J=[0];for(let i=1;i<an.length;i++)J.push(J[i-1]+Math.max(an[i][0]-an[i-1][0],an[i][1]-an[i-1][1],1e-3));
  const tot=J[J.length-1],fa=[],fb=[],ca=[],cb=[];
  for(let i=0;i<N;i++){const j=i/(N-1)*tot;let s=1;while(s<an.length-1&&J[s]<j)s++;const u=Math.max(0,Math.min(1,(j-J[s-1])/(J[s]-J[s-1])));
    fa.push(lp(an[s-1][0],an[s][0],u));fb.push(lp(an[s-1][1],an[s][1],u));ca.push(an[s][0]-an[s-1][0]<.5);cb.push(an[s][1]-an[s-1][1]<.5)}
  return{fa,fb,ca,cb,zz}}
// A zigzag pulled taut: the two U-turns slide toward each other until the zigzag is a flat step, then the step closes
// sideways into a straight string. Built as a polyline with rounded corners, corrected so that it starts exactly on the layout.
function rs(p,m){if(p.length<2)p=[p[0],p[0]];const s=[0];for(let i=1;i<p.length;i++)s.push(s[i-1]+Math.hypot(p[i].x-p[i-1].x,p[i].y-p[i-1].y));const L=s[s.length-1],o=[];let j=0;
  for(let k=0;k<=m;k++){const t=L*k/(m||1);while(j<p.length-2&&s[j+1]<t)j++;const d=(s[j+1]-s[j])||1,u=L?Math.min(1,Math.max(0,(t-s[j])/d)):0;o.push({x:lp(p[j].x,p[j+1].x,u),y:lp(p[j].y,p[j+1].y,u)})}return o}
// corners C1..C4 between the ends; the midpoints of C1C2 and C3C4 are the U-turns' apexes and are marked
function rounded(V,R0){const o=[{...V[0]}],r=[0];for(let i=1;i<V.length-1;i++){const sh=(a,b)=>Math.hypot(V[b].x-V[a].x,V[b].y-V[a].y);
    r.push(Math.min(R0,i===1?sh(0,1):sh(i-1,i)/2,i===V.length-2?sh(i,i+1):sh(i,i+1)/2))}
  for(let i=1;i<V.length-1;i++){const P=V[i-1],C=V[i],Q=V[i+1],l1=Math.hypot(C.x-P.x,C.y-P.y)||1,l2=Math.hypot(Q.x-C.x,Q.y-C.y)||1,q=r[i];
    const a={x:C.x-(C.x-P.x)/l1*q,y:C.y-(C.y-P.y)/l1*q},b={x:C.x+(Q.x-C.x)/l2*q,y:C.y+(Q.y-C.y)/l2*q};
    for(let k=0;k<=8;k++){const u=k/8,w=1-u;o.push({x:w*w*a.x+2*w*u*C.x+u*u*b.x,y:w*w*a.y+2*w*u*C.y+u*u*b.y})}
    if(i===1||i===3)o.push({x:(C.x+Q.x)/2,y:(C.y+Q.y)/2,mk:i===1?1:2})}
  o.push({...V[V.length-1]});return o}
function zigzag(L,k,s,E0,E1){const[ea,eb]=L.pends[k],P=L.ropes[k],[p1,p2]=L.bends.filter(e=>e.pat&&e.pk===k).sort((a,b)=>a.pi-b.pi),c0=L.bd.cuts[ea],c1=L.bd.cuts[eb];
  const shape=(s,E0,E1)=>{const dx=(E0.x-c0.x+E1.x-c1.x)/2,dy=(E0.y-c0.y+E1.y-c1.y)/2,sy=sm(Math.min(1,s/.65)),sx=sm(Math.max(0,(s-.3)/.7)),X=(E0.x+E1.x)/2,Ym=(E0.y+E1.y)/2;
    const x1=lp(2*p1.ax-c0.x+dx,X,sx),y1=lp(p1.ay+dy,Ym,sy),y2=lp(p2.ay+dy,Ym,sy);
    const D=rounded([E0,{x:E0.x,y:y1},{x:x1,y:y1},{x:x1,y:y2},{x:E1.x,y:y2},E1],26),m1=D.findIndex(q=>q.mk===1),m2=D.findIndex(q=>q.mk===2);
    const a1=p1.pi,a2=p2.pi,S1=rs(D.slice(0,m1+1),a1),S2=rs(D.slice(m1,m2+1),a2-a1),S3=rs(D.slice(m2),N-1-a2);
    return[...S1,...S2.slice(1),...S3.slice(1)]};
  const G0=shape(0,c0,c1),Gs=shape(s,E0,E1),f=1-sm(Math.min(1,s*2.5));
  return Gs.map((q,i)=>({x:q.x+(P[i].x-G0[i].x)*f,y:q.y+(P[i].y-G0[i].y)*f,l:P[i].l}))}
const inv=(f,x)=>{let bi=0,bd=1e9;f.forEach((v,i)=>{const d=Math.abs(v-x);if(d<bd){bd=d;bi=i}});return bi};
function scene(m,t){animPrep(m);const A=m.A,B=m.B,T=sm(t),G={ropes:{},ral:{},nodes:{},ends:{},bends:[],seeds:[],fx:[]};
  const thruOn=(L,k)=>Object.keys(L.nodes).filter(u=>L.nodes[u].thru&&!L.pat.has(+u)&&L.nodes[u].pk===k);
  for(const k in A.ropes){if(A.inner.has(k))continue;const a=A.ropes[k],b=B.ropes[k];
    if(!b||B.inner.has(k)){G.ropes[k]=a;G.ral[k]=1-T;continue}
    const P=a.map((p,i)=>({x:lp(p.x,b[i].x,T),y:lp(p.y,b[i].y,T),l:(T<.5?p:b[i]).l}));G.ropes[k]=P;
    thruOn(A,k).forEach(u=>{const q=B.nodes[u];if(q&&q.pk===k)G.nodes[u]={...at(P,lp(A.nodes[u].pi,q.pi,T)),g:A.nodes[u].g}})}
  for(const k in B.ropes)if(!B.inner.has(k)&&!(A.ropes[k]&&!A.inner.has(k))){G.ropes['+'+k]=B.ropes[k];G.ral['+'+k]=T}
  for(const u in A.nodes){if(A.pat.has(+u)||G.nodes[u])continue;const a=A.nodes[u],b=B.nodes[u]||a;G.nodes[u]={...lP(a,b,T),g:a.g}}
  for(const k in A.ends){const a=A.ends[k],b=B.ends[k]||a;G.ends[k]={x:lp(a.x,b.x,T),y:a.y,l:a.l}}
  A.bends.forEach(e=>{if(e.pat)return;const f=B.bends.find(x=>x.u===e.u&&!x.pat)||e;G.bends.push({...e,...lP(e,f,T)})});
  const bs={};B.seeds.forEach(s=>bs[s.k+':'+s.g]=s);
  A.seeds.forEach(s=>{const kk=[];if(s.k<=A.bd.lo)kk.push(s.k);if(s.k>=A.bd.hi)kk.push(s.k-A.bd.hi+B.bd.hi);kk.forEach(k=>{const q=bs[k+':'+s.g];if(q)G.seeds.push({...lP(s,q,T),c:s.c})})});
  const cut=e=>lP(A.bd.cuts[e],B.bd.cuts[e],T);
  if(m.direct)direct(m,t,T,G,cut);
  else{const C=m.hub!=null?lP(A.nodes[m.hub],B.nodes[m.hub],T):lP(m.cA,m.cB,!B.pat.size||!A.pat.size?t:T);
    const sp=!B.pat.size?1:!A.pat.size?0:.5;if(t<sp||sp===1)collapse(m,A,Math.min(1,t/sp),C,cut,G,'a');else collapse(m,B,Math.min(1,(1-t)/(1-sp)),C,cut,G,'b');
    if(m.hub==null&&m.smid>0){const a=1-Math.abs(t-.5)*5;if(a>0)G.fx.push({spark:1,x:C.x,y:C.y,a})}}
  return G}
function collapse(m,L,c,C,cut,G,sd){const st=L.st,hub=m.hub,c1=st.size?sm(Math.min(1,c*2)):0,c2=st.size?sm(Math.max(0,c*2-1)):sm(c),pos={},sc={};
  for(const u of L.pat){const q=L.nodes[u];if(st.has(u))continue;if(u===hub){pos[u]=C;sc[u]=1;continue}sc[u]=m.smid?lp(1,m.smid,c2):1-sm((c2-.72)/.28);if(!q.thru)pos[u]=lP(q,C,c2)}
  for(const[u,s]of st){pos[u]=lP(L.nodes[u],pos[s.v],c1);sc[u]=lp(1,.35,c1)*sc[s.v]}
  for(const k of L.inner){const[a,b]=L.pends[k],P=L.ropes[k],sp=[...st].find(([,s])=>s.k===k),w=sp?c1:c2,nb=sp?pos[sp[1].v]:null;
    const end=e=>{if(isCut(e)){const q=cut(e),o=L.bd.cuts[e];return{d:{x:q.x-o.x,y:q.y-o.y},t:q}}const u=eu(e),o=L.nodes[u];
      if(u===hub)return{d:{x:C.x-o.x,y:C.y-o.y},t:nb||C};if(sp&&u===sp[1].v)return{d:{x:nb.x-o.x,y:nb.y-o.y},t:nb};return{d:{x:0,y:0},t:nb||C}};
    const ea=end(a),eb=end(b),D=[[0,ea.d],[N-1,eb.d]],Tg=[[0,ea.t],[N-1,eb.t]],beads=[...L.pat].filter(u=>L.nodes[u].thru&&L.nodes[u].pk===k);
    beads.forEach(u=>{const q=L.nodes[u];Tg.push([q.pi,nb||C]);if(u===hub)D.push([q.pi,{x:C.x-q.x,y:C.y-q.y}])});
    if(!beads.length&&isCut(a)&&isCut(b))Tg.push([N>>1,C]);
    D.sort((p,q)=>p[0]-q[0]);Tg.sort((p,q)=>p[0]-q[0]);
    const out=P.map((p,i)=>{const d=pw(D,i),g=pw(Tg,i);return{x:lp(p.x+d.x,g.x,w),y:lp(p.y+d.y,g.y,w),l:p.l}});
    G.ropes[sd+k]=out;beads.forEach(u=>{if(u!==hub)pos[u]=at(out,L.nodes[u].pi)})}
  for(const u of L.pat){const q=L.nodes[u];G.nodes[sd+u]={...(pos[u]||q),g:q.g,sc:sc[u],z:st.has(u)?0:u===hub?2:1}}
  L.bends.forEach(e=>{if(e.pat)G.bends.push({...e,...lP(e,C,c2),al:1-c2})})}
function direct(m,t,T,G,cut){const snap0=m.r&&m.r.anim&&m.r.anim.snap;
  if(snap0&&/\(reversed\)$/.test(m.rule)){if(!m.rev){m.rev={A:m.B,B:m.A,r:m.r,rule:'',J:{}};for(const k of m.B.inner)m.rev.J[k]=jointMap(m.B,m.A,k)}return direct(m.rev,1-t,1-T,G,cut)}
  const A=m.A,B=m.B;
  for(const k of A.inner){const a=A.ropes[k],b=B.ropes[k],J=m.J[k];if(J.zz){const[ea,eb]=A.pends[k];G.ropes[k]=J.zz==='A'?zigzag(A,k,T,cut(ea),cut(eb)):zigzag(B,k,1-T,cut(ea),cut(eb));continue}
    G.ropes[k]=J.fa.map((f,i)=>{const p=at(a,f),q=at(b,J.fb[i]),src=J.ca[i]?b[Math.round(J.fb[i])]:J.cb[i]?a[Math.round(f)]:T<.5?a[Math.round(f)]:b[Math.round(J.fb[i])];return{x:lp(p.x,q.x,T),y:lp(p.y,q.y,T),l:src.l}})}
  const ja=u=>inv(m.J[A.nodes[u].pk].fa,A.nodes[u].pi),jb=u=>inv(m.J[B.nodes[u].pk].fb,B.nodes[u].pi);
  const bl=(L,e,j,al,tx)=>{const p=at(G.ropes[e.pk],j);G.bends.push({...e,x:p.x,y:p.y+(e.k==='cup'?18:-18),al,t:tx??e.t})};
  const ba=A.bends.filter(e=>e.pat).sort((a,b)=>a.pi-b.pi),bb=B.bends.filter(e=>e.pat).sort((a,b)=>a.pi-b.pi);
  if(ba.length===bb.length)ba.forEach((e,i)=>bl(A,e,lp(inv(m.J[e.pk].fa,e.pi),inv(m.J[bb[i].pk].fb,bb[i].pi),T),e.t===bb[i].t?1:Math.abs(1-2*T),T<.5?e.t:bb[i].t));
  else{const zi=(e,f)=>m.J[e.pk].zz?e.pi:inv(f,e.pi);ba.forEach(e=>bl(A,e,zi(e,m.J[e.pk].fa),1-sm(Math.min(1,1.6*t))));bb.forEach(e=>bl(B,e,zi(e,m.J[e.pk].fb),sm(1.6*t-.6)))}
  const snap=m.r&&m.r.anim&&m.r.anim.snap;if(snap)return snapAnim(m,t,G,snap);
  m.pairs.forEach(([u,v])=>{const k=A.nodes[u].pk,ga=A.nodes[u].g,gb=B.nodes[v].g;
    G.nodes['p'+u]={...at(G.ropes[k],lp(ja(u),jb(v),T)),g:T<.5?ga:gb,sy:ga===gb?1:Math.max(.06,Math.abs(Math.cos(Math.PI*T))),z:1}});
  const cj=(us,f)=>us.length?us.reduce((s,u)=>s+f(u),0)/us.length:N/2;
  m.loneA.forEach(u=>{const w=sm(Math.min(1,2*t));G.nodes['a'+u]={...at(G.ropes[A.nodes[u].pk],lp(ja(u),cj(m.loneA,ja),w)),g:A.nodes[u].g,sc:1-w,z:0}});
  m.loneB.forEach(u=>{const w=sm(Math.max(0,2*t-1));G.nodes['b'+u]={...at(G.ropes[B.nodes[u].pk],lp(cj(m.loneB,jb),jb(u),w)),g:B.nodes[u].g,sc:w,z:0}})}
// π ∘ ⟨f, g⟩ = f: the pairing splits into f and g, π slides down, snaps g off and carries it away, and f settles.
function snapAnim(m,t,G,s){const A=m.A,B=m.B,k=[...A.inner][0],P=G.ropes[k],ua=[...A.pat],pr=ua.find(u=>A.nodes[u].g===s.pair),pj=ua.find(u=>A.nodes[u].g===s.proj);
  const J=m.J[k],ub=[...B.pat].sort((u,v)=>B.nodes[u].pi-B.nodes[v].pi),iP=inv(J.fa,A.nodes[pr].pi),iJ=inv(J.fa,A.nodes[pj].pi),jb=u=>inv(J.fb,B.nodes[u].pi),iK=ub.reduce((a,u)=>a+jb(u),0)/ub.length;
  const ph=(a,b)=>sm((t-a)/(b-a)),u1=ph(0,.26),u2=ph(.26,.56),u3=ph(.56,.68),u4=ph(.68,1),u5=ph(.84,1),gp=GN(s.pair),col=id=>(id&&GN(id)?GN(id).col:gp.col);
  const base=at(P,iP),off=36*u1,dp={x:base.x+off+170*u4*u4,y:base.y-70*u4};
  if(u1<1)G.nodes['a'+pr]={...base,g:s.pair,al:1-u1,z:2};
  const kp=at(P,lp(iP,iK,u4));
  if(u1>0)G.fx.push({bead:1,x:dp.x,y:dp.y,n:s.drop,col:col(s.dg),al:u1*(1-u4),sc:1-.3*u4,rot:1.1*u4});
  if(u1>0&&u5<1)G.fx.push({bead:1,x:kp.x,y:kp.y,n:s.keep,col:col(s.kg),al:u1*(ub.length>1?1-u5:1)});
  const on=at(P,lp(iJ,Math.min(iJ,iP+16),u2)),grab={x:lp(on.x,dp.x,u3),y:lp(on.y,dp.y-2*BR+2,u3)},pp=u3<1?grab:{x:dp.x,y:dp.y-2*BR+2};
  G.nodes['a'+pj]={...pp,g:s.proj,al:1-u4,sc:1-.3*u4,rot:1.1*u4,z:3};
  if(u5>0)ub.forEach(u=>{G.nodes['b'+u]={...at(P,lp(lp(iP,iK,u4),jb(u),u5)),g:B.nodes[u].g,al:ub.length>1?u5:1,z:1}})}
function swapScene(m,t){const G=lerpL(cur,m.L2,t);if(m.rule==='Eckmann–Hilton'){const k=Math.sin(Math.PI*t)*34;m.cons.forEach((u,j)=>{const q=G.nodes[u];if(q)G.nodes[u]={...q,x:q.x+(j?-k:k)}})}return G}

// ---------- regions ----------
const cols=Math.round((X1-X0)/RC),rows=Math.round((BOT-TOP)/RC);
const hex=h=>[parseInt(h.slice(1,3),16),parseInt(h.slice(3,5),16),parseInt(h.slice(5,7),16)];
function regions(G){
  const Nn=cols*rows,wall=new Uint8Array(Nn),comp=new Int32Array(Nn).fill(-1);
  const cell=(x,y)=>{const cx=Math.floor((x-X0)/RC),cy=Math.floor((y-TOP)/RC);return cx<0||cy<0||cx>=cols||cy>=rows?-1:cy*cols+cx};
  for(const k in G.ropes){if(G.ral&&G.ral[k]!=null&&G.ral[k]<0.5)continue;const p=G.ropes[k];for(let i=0;i<p.length-1;i++){const a=p[i],b=p[i+1],m=Math.ceil(Math.hypot(b.x-a.x,b.y-a.y)/1.5)+1;for(let j=0;j<=m;j++){const c=cell(a.x+(b.x-a.x)*j/m,a.y+(b.y-a.y)*j/m);if(c>=0)wall[c]=1}}}
  let nc=0;const mem=[];
  for(let i=0;i<Nn;i++){if(wall[i]||comp[i]>=0)continue;const q=[i],mm=[];comp[i]=nc;while(q.length){const c=q.pop();mm.push(c);const x=c%cols,y=(c/cols)|0;for(const[dx,dy]of[[1,0],[-1,0],[0,1],[0,-1]]){const X=x+dx,Y=y+dy;if(X<0||Y<0||X>=cols||Y>=rows)continue;const j=Y*cols+X;if(!wall[j]&&comp[j]<0){comp[j]=nc;q.push(j)}}}mem.push(mm);nc++}
  const votes=Array.from({length:nc},()=>({}));
  for(const s of G.seeds){let c=cell(s.x,s.y);if(c<0)continue;if(comp[c]<0){for(const d of[1,-1,2,-2,3,-3]){const c2=cell(s.x+d*RC,s.y);if(c2>=0&&comp[c2]>=0){c=c2;break}}}if(comp[c]>=0){const v=votes[comp[c]];v[s.c]=(v[s.c]||0)+1}}
  const bc=baseCat(),cat=votes.map(v=>{let b=bc,m=0;for(const k in v)if(v[k]>m){m=v[k];b=k}return b});
  const off=document.createElement('canvas');off.width=cols;off.height=rows;const ox=off.getContext('2d'),im=ox.createImageData(cols,rows);
  for(let i=0;i<Nn;i++){let c=comp[i];if(c<0){const x=i%cols,y=(i/cols)|0;for(const[dx,dy]of[[1,0],[-1,0],[0,1],[0,-1],[2,0],[-2,0],[0,2],[0,-2]]){const X=x+dx,Y=y+dy;if(X>=0&&Y>=0&&X<cols&&Y<rows&&comp[Y*cols+X]>=0){c=comp[Y*cols+X];break}}}im.data.set([...hex(CD[c>=0?cat[c]:bc][2]).map(v=>255-(255-v)*.42),255],i*4)}
  ox.putImageData(im,0,0);
  const labels=[];mem.forEach((m,ci)=>{if(m.length<160||!CD[cat[ci]][0])return;let sx=0,sy=0;m.forEach(c=>{sx+=c%cols;sy+=(c/cols)|0});sx/=m.length;sy/=m.length;let best=m[0],bd2=1e9;m.forEach(c=>{const d=Math.hypot(c%cols-sx,((c/cols)|0)-sy);if(d<bd2){bd2=d;best=c}});labels.push({x:X0+(best%cols+.5)*RC,y:TOP+(((best/cols)|0)+.5)*RC,t:CD[cat[ci]][0]})});
  return{off,labels};
}

// ---------- drawing ----------
function path(ctx,p,a,b){ctx.beginPath();ctx.moveTo(p[a].x,p[a].y);for(let i=a+1;i<b;i++){ctx.quadraticCurveTo(p[i].x,p[i].y,(p[i].x+p[i+1].x)/2,(p[i].y+p[i+1].y)/2)}ctx.lineTo(p[b].x,p[b].y)}
const SERIF='"STIX Two Text","Times New Roman",Times,serif',INK='#111',ACC='#a11d10',BF='italic 18px '+SERIF;
function beadW(ctx,name){ctx.font=BF;return Math.max(2*BR,ctx.measureText(name).width+24)}
function bead(ctx,x,y,name,col,glow,al,sc,sy,rot){if((sc??1)<=0.02||(al??1)<=0.01)return;ctx.save();ctx.globalAlpha=al??1;ctx.translate(x,y);if(rot)ctx.rotate(rot);ctx.scale(sc??1,(sc??1)*(sy??1));const w=beadW(ctx,name),h=2*BR;
  const shape=()=>{ctx.beginPath();if(w<=2*BR+0.5)ctx.arc(0,0,BR,0,7);else ctx.roundRect(-w/2,-h/2,w,h,BR)};
  if(glow){ctx.save();ctx.translate(0,0);ctx.beginPath();ctx.roundRect(-w/2-7,-h/2-7,w+14,h+14,BR+7);ctx.fillStyle='rgba(161,29,16,.16)';ctx.fill();ctx.restore()}
  shape();ctx.fillStyle='#fff';ctx.fill();ctx.lineWidth=1.6;ctx.strokeStyle=INK;ctx.stroke();
  ctx.fillStyle=INK;ctx.font=BF;ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText(name,0,1);ctx.restore()}
let FS=1; // larger lettering on small boards
function label(ctx,t,x,y,col,sz,al){ctx.globalAlpha=al??1;ctx.font=`italic ${(sz||16)*FS}px ${SERIF}`;ctx.textAlign='center';ctx.textBaseline='middle';ctx.lineWidth=4;ctx.strokeStyle='rgba(255,255,255,.9)';ctx.strokeText(t,x,y);ctx.fillStyle=col;ctx.fillText(t,x,y);ctx.globalAlpha=1}
const wcol=l=>lv.WI[l]?.col||'#888';
function drawG(ctx,G,reg,o){
  o=o||{};
  ctx.fillStyle='#fff';ctx.fillRect(0,0,W,W);
  ctx.save();ctx.imageSmoothingEnabled=true;ctx.drawImage(reg.off,X0,TOP,X1-X0,BOT-TOP);ctx.restore();
  ctx.font='italic 30px '+SERIF;ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle='rgba(30,25,40,.22)';reg.labels.forEach(l=>ctx.fillText(l.t,l.x,l.y));
  ctx.strokeStyle='#bbb';ctx.lineWidth=1;ctx.beginPath();ctx.moveTo(X0,TOP);ctx.lineTo(X1,TOP);ctx.moveTo(X0,BOT);ctx.lineTo(X1,BOT);ctx.stroke();
  ctx.lineCap='round';ctx.lineJoin='round';
  for(const k in G.ropes){const p=G.ropes[k];ctx.globalAlpha=G.ral?.[k]??1;
    if(o.hi&&o.hi.has(k)){ctx.strokeStyle='rgba(161,29,16,.16)';ctx.lineWidth=16;path(ctx,p,0,N-1);ctx.stroke()}
        let a=0;for(let i=1;i<=N;i++){if(i===N||p[i].l!==p[a].l){ctx.strokeStyle=wcol(p[a].l);ctx.lineWidth=o.small?5:3;path(ctx,p,a,Math.min(i,N-1));ctx.stroke();a=i}}
    ctx.globalAlpha=1}
  for(const k in G.ends){const e=G.ends[k];label(ctx,wn(e.l),e.x,e.y,wcol(e.l),18)}
  if(!o.small){G.bends.forEach(b=>label(ctx,b.t,b.x,b.y,INK,18,b.al));
    for(const k in G.ropes){if((G.ral?.[k]??1)<0.5)continue;const p=G.ropes[k];let a=0;for(let i=1;i<=N;i++){if(i===N||p[i].l!==p[a].l){if(i-a>14){const m=(a+i)>>1,q=p[m],tx=p[Math.min(N-1,m+1)].x-p[m-1].x,ty=p[Math.min(N-1,m+1)].y-p[m-1].y,l=Math.hypot(tx,ty)||1,s=ty<0?1:-1;label(ctx,wn(p[a].l),q.x-s*Math.abs(ty/l)*20-6,q.y,wcol(p[a].l),16)}a=i}}}}
  const ks=Object.keys(G.nodes).sort((a,b)=>(G.nodes[a].z??1)-(G.nodes[b].z??1));
  for(const u of ks){const b=G.nodes[u],g=GN(b.g);bead(ctx,b.x,b.y,g.n,g.col||'#555',o.hb==u,G.nal?.[u]??b.al,b.sc,b.sy,b.rot)}
  for(const f of G.fx||[])if(f.bead)bead(ctx,f.x,f.y,f.n,f.col,false,f.al,f.sc,1,f.rot);
}

// ---------- state & interaction ----------
let S,goal,cur,curM=[],undo=[],log=[],hists=[],logs=[],pi=0,won=false,anim=null,drag=null,hover=null,preview=null,reg=null,regKey='';
let solved=new Set();try{solved=new Set(JSON.parse(localStorage.getItem('zigzag-solved-v3')||'[]'))}catch(e){}
const cv=document.getElementById('cv');let K=1;
function setState(S2){S=S2;cur=layout(S);curM=moves(S);curM.forEach(m=>{if(!m.blocked)m.L2=layout(m.S2)});renderMoves()}
function toW(e){const b=cv.getBoundingClientRect();return{x:(e.clientX-b.left)/b.width*W,y:(e.clientY-b.top)/b.height*W}}
function pickH(p,touch){let best=null,bd2=1e9;const ctx=cv.getContext('2d');for(const u in cur.nodes){const b=cur.nodes[u],hw=beadW(ctx,GN(b.g).n)/2+6,dx=Math.abs(b.x-p.x),dy=Math.abs(b.y-p.y);if(dx<hw&&dy<BR+8){const d=dx+dy;if(d<bd2){bd2=d;best={t:'n',u}}}}if(best)return best;
  bd2=touch?28:18;for(const k in cur.ropes)cur.ropes[k].forEach((q,i)=>{const d=Math.hypot(q.x-p.x,q.y-p.y);if(d<bd2){bd2=d;best={t:'r',k,i}}});return best}
function posOf(L,h){return h.t==='n'?L.nodes[h.u]:(L.ropes[h.k]||[])[h.i]}
function anyPos(L,u){return L.nodes[u]||L.bends.find(b=>b.u==u)}
function candFor(h){const a=posOf(cur,h);if(!a)return[];return curM.filter(m=>!m.blocked).map(m=>{const b=posOf(m.L2,h);let d=b?{x:b.x-a.x,y:b.y-a.y}:null;
  if(h.t==='n'&&(!d||Math.hypot(d.x,d.y)<8)&&m.cons&&m.cons.includes(+h.u)&&m.kind==='rule'){const ps=m.cons.map(u=>anyPos(cur,u)).filter(Boolean);let cx=0,cy=0;ps.forEach(q=>{cx+=q.x;cy+=q.y});cx/=ps.length;cy/=ps.length;d={x:cx-a.x,y:cy-a.y};if(Math.hypot(d.x,d.y)<10)d={x:0,y:-36}}
  return d?{m,d}:null}).filter(c=>c&&Math.hypot(c.d.x,c.d.y)>8)}
// A new pull finishes the move in progress at once, so no click is lost to an animation.
function settle(){if(!anim)return;const a=anim;anim=null;if(a.to===1)commit(a.m)}
cv.addEventListener('pointerdown',e=>{const had=anim;settle();if(had&&won||!document.getElementById('win').hidden)return;const p=toW(e),h=pickH(p,e.pointerType==='touch');if(!h)return;e.preventDefault();try{cv.setPointerCapture(e.pointerId)}catch(_){}drag={h,p0:p,c:candFor(h),t:0,m:null,v:{x:0,y:0}};cv.classList.add('drag')});
// A finger on a string or bead drags it. Anywhere else on the board scrolls the page.
cv.addEventListener('touchstart',e=>{if(e.touches.length===1&&document.getElementById('win').hidden&&pickH(toW(e.touches[0]),true))e.preventDefault()},{passive:false});
cv.addEventListener('pointermove',e=>{const p=toW(e);if(!drag){hover=anim?null:pickH(p,e.pointerType==='touch');cv.style.cursor=hover?'grab':'default';return}
  const v={x:p.x-drag.p0.x,y:p.y-drag.p0.y};drag.v=v;let best=null,bt=0;for(const c of drag.c){const dd=c.d.x*c.d.x+c.d.y*c.d.y,dot=v.x*c.d.x+v.y*c.d.y,cos=dot/Math.sqrt(dd)/(Math.hypot(v.x,v.y)||1);if(cos>0.5){const t=dot/dd;if(t>bt){bt=t;best=c}}}
  drag.m=best?best.m:null;drag.t=best?Math.min(1,bt):0});
function release(e){if(!drag)return;const d=drag;drag=null;cv.classList.remove('drag');const moved=Math.hypot(d.v.x,d.v.y);
  if(d.m&&d.t>=0.4)apply(d.m,d.t);
  else if(moved<5){if(d.c.length===1)apply(d.c[0].m,0);else if(d.c.length>1)say('More than one rule moves this. Pull it in the direction you want, or pick a rule from the list.');else say(nothingMsg())}
  else if(d.m)anim={m:d.m,t0:performance.now(),from:d.t,to:0};
  else if(moved>25)say(nothingMsg())}
function nothingMsg(){const b=curM.find(m=>m.blocked);return b?`No rule moves it that way. Note: ${b.eq.replace(/<[^>]+>/g,'')}.`:'No rule moves it that way. '+(matchMedia('(hover:none)').matches?'The rules that apply are listed below the board.':'Hover a rule in the list to see what it does.')}
cv.addEventListener('pointerup',release);cv.addEventListener('pointercancel',release);cv.addEventListener('pointerleave',()=>{hover=null});
function apply(m,from){anim={m,t0:performance.now(),from:from||0,to:1}}
function commit(m){undo.push({S,log:log.slice(),h:hists[pi].slice()});hists[pi].push(m);log.push(`<b>${m.rule}</b> <span class="m">${m.eq}</span>`);logs[pi]=log;setState(m.S2);renderLog();
  if(key(S)===key(goal)&&!won){if(pi<lv.P.length-1){won=true;say(`Part ${pi+1} proved. On to part ${pi+2}.`);later(()=>startPart(pi+1),900)}else{won=true;later(showWin,250)}}}
// Skip a delayed step if the player has undone the move or changed level meanwhile.
function later(f,ms){const s=S;setTimeout(()=>{if(won&&S===s)f()},ms)}
let tt=0;function say(m){const T=document.getElementById('toast');T.textContent=m;T.classList.add('on');clearTimeout(tt);tt=setTimeout(()=>T.classList.remove('on'),2800)}
const ease=t=>t<.5?2*t*t:1-2*(1-t)*(1-t);
function frame(now){
  try{
    let G=cur,m=null,t=0,hi=null,hb=null;
    if(anim){const am=anim.m,dur=matchMedia('(prefers-reduced-motion: reduce)').matches?1:am.kind==='swap'?(am.rule==='Eckmann–Hilton'?520:300):am.r&&am.r.anim&&am.r.anim.snap?1300:760,k=Math.min(1,(now-anim.t0)/dur);t=anim.from+(anim.to-anim.from)*(am.band?k:ease(k));m=anim.m;if(k>=1){const a=anim;anim=null;if(a.to===1){commit(a.m);G=cur;m=null}}}
    else if(drag&&drag.m){m=drag.m;t=drag.t}
    else if(preview){m=preview;t=0.35}
    if(m)G=m.band?scene(m,t):swapScene(m,t);
    const rk=m?'x'+t.toFixed(3)+m.rule+m.i+key(m.S2):'c'+key(S)+pi;if(rk!==regKey||!reg){reg=regions(G);regKey=rk}
    const h=drag?drag.h:hover;if(h){if(h.t==='r')hi=new Set([h.k]);else hb=h.u}
    const ctx=cv.getContext('2d');ctx.setTransform(1,0,0,1,0,0);ctx.clearRect(0,0,cv.width,cv.height);ctx.setTransform(K,0,0,K,0,0);
    drawG(ctx,G,reg,{hi,hb});
    if(h&&!anim&&!(drag&&drag.m)){const a=posOf(cur,h);if(a)(drag?drag.c:candFor(h)).forEach(c=>arrow(ctx,a,c.d,c.m.rule))}
  }catch(err){console.error(err);anim=null;drag=null}
  requestAnimationFrame(frame);
}
function arrow(ctx,a,d,txt){const l=Math.hypot(d.x,d.y),ux=d.x/l,uy=d.y/l,L=Math.min(l,70),bx=a.x+ux*L,by=a.y+uy*L;ctx.save();ctx.strokeStyle=ctx.fillStyle=ACC;ctx.lineWidth=1.6;ctx.setLineDash([5,4]);ctx.beginPath();ctx.moveTo(a.x+ux*16,a.y+uy*16);ctx.lineTo(bx,by);ctx.stroke();ctx.setLineDash([]);ctx.beginPath();ctx.moveTo(bx+ux*8,by+uy*8);ctx.lineTo(bx-uy*6,by+ux*6);ctx.lineTo(bx+uy*6,by-ux*6);ctx.fill();ctx.restore();ctx.font=`${14*FS}px Helvetica,Arial,sans-serif`;ctx.textAlign=ux<-0.3?'right':ux>0.3?'left':'center';ctx.textBaseline=uy<-0.3?'bottom':uy>0.3?'top':'middle';ctx.lineWidth=4;ctx.strokeStyle='rgba(255,255,255,.95)';const tx=bx+ux*14,ty=by+uy*14;ctx.strokeText(txt,tx,ty);ctx.fillStyle=INK;ctx.fillText(txt,tx,ty)}
function fit(){const d=devicePixelRatio||1,w=cv.clientWidth;cv.width=Math.round(w*d);cv.height=Math.round(w*d);K=cv.width/W;FS=w<480?1.35:1}
const ro=new ResizeObserver(fit);ro.observe(cv);

// ---------- checking: every reachable move, and a solution ----------
function withU(St){return{bottom:St.bottom,layers:St.layers.map(l=>({...l,u:++UID}))}}
function leanAll(i,cap){load(i);cap=cap||3000;const out=[],paths=[];let edges=0,states=0;
  lv.P.forEach((P,k)=>{const st=withU(P.start),seen=new Map([[key(st),st]]),q=[st],par2=new Map();
    while(q.length){const s=q.shift();for(const m of moves(s)){if(m.blocked)continue;edges++;out.push({from:s,m});const kk=key(m.S2);if(!seen.has(kk)&&seen.size<cap){seen.set(kk,m.S2);par2.set(kk,{from:key(s),m});q.push(m.S2)}}}
    states+=seen.size;const path=[];let c=key(P.goal);while(par2.has(c)){const p=par2.get(c);path.unshift(p.m);c=p.from}paths.push(seen.has(key(P.goal))?path:null)});
  const sig=leanSig(),lem=(o,n)=>`theorem e${n} ${sig} :\n    ${leanDiagram(o.from)} =\n    ${leanDiagram(o.m.S2)} := by\n  ${o.m.lean}\n`;
  return{edges,states,solved:paths.every(Boolean),moves:paths.map(p=>p&&p.length),lemmas:out.map(lem),solution:paths.every(Boolean)?leanProof(paths,null,lv.P.length):null}}

// ---------- panel ----------
function renderMoves(){const ul=document.getElementById('mv');ul.innerHTML=curM.map((m,i)=>m.blocked?`<li class="no"><b>${m.rule} blocked</b>${m.eq}</li>`:`<li><button id="mv${i}"><b>${m.rule}</b><span class="m">${m.eq}</span></button></li>`).join('');
  curM.forEach((m,i)=>{if(m.blocked)return;const b=document.getElementById('mv'+i);b.onclick=()=>{if(!anim){preview=null;apply(m,0)}};b.onmouseenter=b.onfocus=()=>{preview=m};b.onmouseleave=b.onblur=()=>{if(preview===m)preview=null}})}
function renderLog(){document.getElementById('undo').disabled=!undo.length;document.getElementById('reset').disabled=!log.length;const L=document.getElementById('log');L.innerHTML=log.map(x=>`<li>${x}</li>`).join('');L.scrollTop=L.scrollHeight;document.getElementById('lean').textContent=leanProof(hists,S,pi)}
function showWin(){solved.add(lv.name);try{localStorage.setItem('zigzag-solved-v3',JSON.stringify([...solved]))}catch(e){}
  document.getElementById('wstmt').innerHTML=lv.stmt;
  document.getElementById('wlog').innerHTML=logs.map((lg,k)=>(lv.P.length>1?`<li class="pt">Part ${k+1}${lv.P[k].t?': '+lv.P[k].t:''}</li>`:'')+lg.map(x=>`<li>${x}</li>`).join('')).join('');
  document.getElementById('next').textContent=li<LV.length-1?'Next lemma':'Back to the start';
  document.getElementById('win').hidden=false;renderLv()}
function renderLv(){const c=LV[li].ch;
  document.getElementById('chs').innerHTML=CH.map((h,k)=>{const ls=LV.filter(l=>l.ch===k),d=ls.filter(l=>solved.has(l.name)).length;return`<button id="ch${k}" class="${k===c?'cur':''} ${d===ls.length?'ok':''}" aria-label="Chapter ${k+1}: ${h.t}, ${d} of ${ls.length} solved"><b>${h.s}</b><span>${d}/${ls.length}</span></button>`}).join('');
  CH.forEach((h,k)=>document.getElementById('ch'+k).onclick=()=>load(LV.findIndex(l=>l.ch===k)));
  document.getElementById('chname').textContent=`${CH[c].s==='Extra'?'':CH[c].s+' '}${CH[c].t}`;document.getElementById('chabout').textContent=CH[c].about;
  document.getElementById('lvs').innerHTML=LV.map((l,i)=>l.ch!==c?'':`<button id="lv${i}" class="${solved.has(l.name)?'ok':''} ${i===li?'cur':''}" aria-label="Level ${c+1}.${levelNo(i)}: ${l.name}">${c+1}.${levelNo(i)}</button>`).join('');
  LV.forEach((l,i)=>{if(l.ch===c)document.getElementById('lv'+i).onclick=()=>load(i)})}
function thumb(id,G){const c=document.getElementById(id),x=c.getContext('2d');x.setTransform(1,0,0,1,0,0);x.clearRect(0,0,c.width,c.height);x.setTransform(c.width/W,0,0,c.width/W,0,0);drawG(x,G,regions(G),{small:true})}
function startPart(k){pi=k;const P=lv.P[k];goal=P.goal;undo=[];log=logs[k]||[];won=false;anim=null;drag=null;preview=null;setState(withU(P.start));
  document.getElementById('part').hidden=lv.P.length<2;document.getElementById('part').textContent=`Part ${k+1} of ${lv.P.length}${P.t?': '+P.t:''}`;
  thumb('tl',cur);thumb('tr',layout(withU(goal)));renderLog()}
function load(i){li=i;lv=LV[i];prep(lv);
  for(const P of lv.P)for(const s of[P.start,P.goal])if(!typecheck(s))console.error('ill-typed',lv.name);
  hists=lv.P.map(()=>[]);logs=lv.P.map(()=>[]);
  document.getElementById('lname').textContent=`${lv.ch+1}.${levelNo(i)} ${lv.name}`;document.getElementById('ref').textContent=lv.ref?`Paper: ${lv.ref}`:'Not in the paper';
  document.getElementById('stmt').innerHTML=lv.stmt;document.getElementById('blurb').innerHTML=lv.blurb;
  const h=document.getElementById('hint');h.textContent=lv.hint;h.hidden=true;document.getElementById('win').hidden=true;
  startPart(0);renderLv()}
document.getElementById('undo').onclick=()=>{if(anim){const a=anim;anim=null;if(a.to===1)return}const u=undo.pop();if(!u)return;log=u.log;logs[pi]=log;hists[pi]=u.h;won=false;setState(u.S);renderLog()};
document.getElementById('reset').onclick=()=>{hists[pi]=[];logs[pi]=[];startPart(pi)};
document.getElementById('hbtn').onclick=()=>{const h=document.getElementById('hint');h.hidden=!h.hidden};
document.getElementById('next').onclick=()=>load((li+1)%LV.length);
document.getElementById('copy').onclick=async()=>{try{await navigator.clipboard.writeText(document.getElementById('lean').textContent);say('Lean proof copied.')}catch(e){say('Copy was blocked. Select the text and copy it instead.')}};
document.getElementById('kcopy').onclick=async()=>{try{await navigator.clipboard.writeText(document.getElementById('kern').textContent);say('Kernel copied.')}catch(e){say('Copy was blocked. Select the text and copy it instead.')}};
document.getElementById('wcopy').onclick=()=>document.getElementById('copy').click();
document.getElementById('stay').onclick=()=>{document.getElementById('win').hidden=true};
addEventListener('keydown',e=>{if((e.metaKey||e.ctrlKey)&&e.key==='z'){e.preventDefault();document.getElementById('undo').click()}});
window.__movesAt=s=>moves(s).filter(m=>!m.blocked);
window.__zz={leanAll,leanProof:()=>leanProof(hists,S,pi),LV,CH,load,moves:()=>curM,apply:m=>commit(m),get S(){return S},get won(){return won},get pi(){return pi},get cur(){return cur},candFor,
  film(m,ts,w){w=w||300;const c=document.createElement('canvas');c.width=w*ts.length;c.height=w;const x=c.getContext('2d');ts.forEach((t,i)=>{const G=t<=0?cur:m.band?scene(m,t):swapScene(m,t);x.setTransform(w/W,0,0,w/W,i*w,0);drawG(x,G,regions(G),{})});return c.toDataURL()}};
function start(d){load(d&&d.li!=null&&d.li<LV.length?d.li:0);fit();requestAnimationFrame(frame)}
document.fonts&&document.fonts.ready.then(()=>{if(lv&&!log.length)load(li)});
start({});

}
