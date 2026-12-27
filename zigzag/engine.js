// The levels, the rules, and the drawing and movement of string diagrams. Used by the game and by the homepage.
let S,cur; // the diagram on the board, and its layout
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
// A picture is made of points (beads, bends, and the ends of strings) and strands. A strand is a vertical line at some x,
// joined to a point at each end by a rounded corner. Everything is drawn from these few numbers, both at rest and in motion,
// so a moving diagram is always a proper string diagram.
function gapCat(w,g){if(!w.length)return baseCat();return g===0?lv.WI[w[0]].cod:lv.WI[w[g-1]].dom}
function place(S){
  const n=S.layers.length,sp=(BOT-TOP)/(n+1),Y=i=>BOT-(i+1)*sp,cc=Math.min(24,sp*0.4),strands=[],mk=(lab,bot)=>{const s={lab,bot,sl:[],top:null,on:[]};strands.push(s);return s};
  let w=S.bottom.map((lab,k)=>mk(lab,{t:'b',k}));const slw=[w.slice()],nodes=[],bends=[];
  S.layers.forEach((L,i)=>{const y=Y(i),g=GN(L.g),ni=g.ins.length,no=g.outs.length;
    if(g.shape==='cup'){const e={k:'cup',y,g:L.g,u:L.u,li:i};e.l=mk(g.outs[0],{t:'e',e,p:'l'});e.r=mk(g.outs[1],{t:'e',e,p:'r'});w.splice(L.p,0,e.l,e.r);bends.push(e)}
    else if(g.shape==='cap'){const e={k:'cap',y,g:L.g,u:L.u,li:i,l:w[L.p],r:w[L.p+1]};e.l.top={t:'e',e,p:'l'};e.r.top={t:'e',e,p:'r'};w.splice(L.p,2);bends.push(e)}
    else if(ni===1&&no===1){const s=w[L.p],nd={u:L.u,g:L.g,y,thru:s,li:i};s.on.push({nd,lab:g.outs[0]});nodes.push(nd)}
    else{const nd={u:L.u,g:L.g,y,li:i,ins:w.slice(L.p,L.p+ni)};nd.ins.forEach((s,j)=>s.top={t:'n',nd,p:'i'+j});nd.outs=g.outs.map((lab,j)=>mk(lab,{t:'n',nd,p:'o'+j}));
      if(!ni&&!no)nd.gap=[w[L.p-1]||null,w[L.p]||null];w.splice(L.p,ni,...nd.outs);nodes.push(nd)}
    slw.push(w.slice())});
  w.forEach((s,k)=>s.top={t:'t',k});
  slw.forEach(ws=>{const m=ws.length,gp=m>1?Math.min(95,470/(m-1)):0;ws.forEach((s,k)=>s.sl.push(300+(k-(m-1)/2)*gp))});
  strands.forEach(s=>s.x=s.sl.reduce((a,b)=>a+b,0)/s.sl.length);
  for(let it=0;it<80;it++)slw.forEach(ws=>{for(let k=0;k<ws.length-1;k++){const a=ws[k],b=ws[k+1],d=b.x-a.x;if(d<50){const f=(50-d)/2;a.x-=f;b.x+=f}}});
  strands.forEach(s=>s.x=Math.max(X0+24,Math.min(X1-24,s.x)));
  nodes.forEach(nd=>{if(nd.thru){nd.x=nd.thru.x;return}const ss=[...nd.ins,...nd.outs];if(ss.length)nd.x=ss.reduce((a,s)=>a+s.x,0)/ss.length;else{const[l,r]=nd.gap;nd.x=((l?l.x:X0+10)+(r?r.x:X1-10))/2}});
  bends.forEach(e=>{e.x=(e.l.x+e.r.x)/2;e.h=Math.min(26,sp*0.42,Math.abs(e.r.x-e.l.x)/2)});
  const lev=k=>n===0?(BOT+TOP)/2:k===0?(BOT+Y(0))/2:k===n?(Y(n-1)+TOP)/2:(Y(k-1)+Y(k))/2;
  return{n,cc,strands,nodes,bends,slw,lev}}
// The points and strands of a placed diagram. Strands stop at every bead, so each has one label. "skip" leaves some beads out,
// and "via" adds unmarked points on strands. A strand keeps its name for as long as its two ends do.
function skeleton(L,skip,via){const pts={},sts={},of=new Map(),nm=e=>(e.nm??e.u);
  L.nodes.forEach(q=>{if(!skip||!skip(q))pts[q.u]={x:q.x,y:q.y}});L.bends.forEach(e=>pts[nm(e)]={x:e.x,y:e.y});
  const end=e=>e.t==='b'?{k:'b'+e.k,p:null,c:0,r:1}:e.t==='t'?{k:'t'+e.k,p:null,c:0,r:1}:e.t==='e'?{k:nm(e.e)+e.p,p:nm(e.e),c:e.e.h,r:0}:{k:e.nd.u+e.p,p:e.nd.u,c:L.cc,r:1};
  for(const s of L.strands){const mid=[];let lab=s.lab;for(const o of s.on){mid.push({y:o.nd.y,id:o.nd.u,skip:skip&&skip(o.nd),lab:o.lab})}
    const v=via&&via.get(s);if(v){mid.push({y:v.y,id:v.id});pts[v.id]={x:s.x,y:v.y}}mid.sort((a,b)=>b.y-a.y);
    let a=end(s.bot);const mine=[],add=b=>{const st={id:a.k+'|'+b.k,x:s.x,l:lab,a:a.p,ca:a.c,ra:a.r,b:b.p,cb:b.c,rb:b.r};sts[st.id]=st;mine.push(st)};
    for(const q of mid){if(!q.skip){add({k:q.id+'i0',p:q.id,c:0,r:1});a={k:q.id+'o0',p:q.id,c:0,r:1}}if(q.lab)lab=q.lab}
    add(end(s.top));of.set(s,mine)}
  return{pts,sts,of}}
// The curve of one strand, from its lower end to its upper end, and the stretch of it that is vertical.
function trace(st,pts){const A=st.a==null?null:pts[st.a],B=st.b==null?null:pts[st.b],x=st.x,y0=A?A.y:BOT,y1=B?B.y:TOP,room=Math.max(0,y0-y1);
  let ca=A?Math.min(st.ca,Math.abs(A.x-x)*1.5):0,cb=B?Math.min(st.cb,Math.abs(B.x-x)*1.5):0;if(ca+cb>room){const f=room/(ca+cb);ca*=f;cb*=f}
  const o=[],corner=(P,c,r,up,e)=>{const q=[],dx=P.x-x,w=Math.abs(dx),m=Math.min(w,2.2*c),rx=(m+(w-m)*r)*Math.sign(dx),ye=P.y+(up?c:-c);
    if(w>.01){if(Math.abs(rx)<w-.01)q.push({x:P.x,y:P.y});for(let j=0;j<=10;j++){const t=j/10,u=1-t;q.push({x:lp(u*u*(x+rx)+(1-u*u)*x,lp(P.x,x,sm(t)),e||0),y:lp((1-t*t)*P.y+t*t*ye,lp(P.y,ye,t),e||0)})}}else q.push({x:P.x,y:P.y},{x,y:ye});return q};
  if(A)o.push(...corner(A,ca,st.ra,false,st.ea));else o.push({x,y:BOT});
  const va=y0-ca,vb=y1+cb,m=Math.max(1,Math.ceil(Math.abs(va-vb)/6));for(let j=1;j<m;j++)o.push({x,y:va+(vb-va)*j/m});
  if(B)o.push(...corner(B,cb,st.rb,true,st.eb).reverse());else o.push({x,y:TOP});
  return{p:o,va,vb}}
// Lettering beside a strand, and which category lies on each side of it.
function notes(G,x,va,vb,l){const h=va-vb;if(h>20)G.labs.push({x:x-16,y:(va+vb)/2,l,al:Math.min(1,(h-20)/22)});
  const w=lv.WI[l],m=Math.max(1,Math.round(h/40));if(h>4)for(let j=0;j<m;j++){const y=va-h*(j+.5)/m;G.seeds.push({x:x-8,y,c:w.cod},{x:x+8,y,c:w.dom})}}
function layout(S){const L=place(S),K=skeleton(L),G={ropes:{},labs:[],seeds:[],nodes:{},ends:{},bends:[]},tr={},at={};
  for(const id in K.sts){const s=K.sts[id],t=tr[id]=trace(s,K.pts);t.p.forEach(p=>p.l=s.l);notes(G,s.x,t.va,t.vb,s.l);if(s.a!=null)(at[s.a]=at[s.a]||[]).push(id);if(s.b!=null)(at[s.b]=at[s.b]||[]).push(id)}
  // Join strands into whole strings, through beads and bends.
  const pass=new Set([...L.nodes.filter(q=>q.thru),...L.bends].map(q=>q.u)),stop=p=>p==null||!pass.has(p),seen=new Set();
  for(const id in K.sts){const s=K.sts[id];if(seen.has(id)||!(stop(s.a)||stop(s.b)))continue;let up=stop(s.a),c=id;const out=[],k1=up?id.split('|')[0]:id.split('|')[1];let k2;
    for(;;){seen.add(c);const t=K.sts[c];out.push(...(up?tr[c].p:tr[c].p.slice().reverse()));const e=up?t.b:t.a;k2=c.split('|')[up?1:0];if(stop(e))break;c=at[e].find(i=>i!==c);up=K.sts[c].a===e}
    G.ropes[k1<k2?k1:k2]=resampleR(k1<k2?out:out.reverse())}
  L.strands.forEach(s=>{if(s.bot.t==='b')G.ends['b'+s.bot.k]={x:s.x,y:BOT+20,l:s.lab};if(s.top.t==='t')G.ends['t'+s.top.k]={x:s.x,y:TOP-18,l:s.on.length?s.on[s.on.length-1].lab:s.lab}});
  L.nodes.forEach(q=>G.nodes[q.u]={x:q.x,y:q.y,g:q.g,thru:!!q.thru});L.bends.forEach(e=>G.bends.push(bendAt(e,e)));
  return G}
const bendAt=(e,p,al)=>({x:p.x,y:p.y+(e.k==='cup'?18:-18),t:GN(e.g).n,u:e.u,k:e.k,al:al??1});
function resampleR(p){const s=[0];for(let i=1;i<p.length;i++)s.push(s[i-1]+Math.hypot(p[i].x-p[i-1].x,p[i].y-p[i-1].y));const L=s[s.length-1]||1,o=[];let j=0;for(let k=0;k<N;k++){const t=L*k/(N-1);while(j<p.length-2&&s[j+1]<t)j++;const sp=(s[j+1]-s[j])||1,u=Math.min(1,Math.max(0,(t-s[j])/sp));o.push({x:p[j].x+(p[j+1].x-p[j].x)*u,y:p[j].y+(p[j+1].y-p[j].y)*u,l:u<.5?p[j].l:p[j+1].l})}return o}

// ---------- motion ----------
// Every move slides the points and strands of one picture to those of the next, and draws the strings afresh in each frame.
// Slide: two things swap heights. Both pictures have the same points and strands.
// Thread: a rule moves a bead along a string, for example round a bend. The bead rides on the string and recolours it as it goes.
// Knot: everything that the rule touches is drawn into one point, and the other side of the rule comes out of it. If the other
// side is a plain string, as when a snake is pulled straight, everything is simply drawn into that string.
const sm=t=>t<=0?0:t>=1?1:t*t*(3-2*t),lp=(a,b,t)=>a+(b-a)*t,lP=(a,b,t)=>({x:lp(a.x,b.x,t),y:lp(a.y,b.y,t)});
function at(P,f){const i=Math.max(0,Math.min(N-1,f)),a=Math.floor(i),b=Math.min(N-1,a+1),u=i-a;return{x:lp(P[a].x,P[b].x,u),y:lp(P[a].y,P[b].y,u)}}
const mixS=(a,b,t)=>({...a,x:lp(a.x,b.x,t),ca:lp(a.ca,b.ca,t),cb:lp(a.cb,b.cb,t),ra:lp(a.ra,b.ra,t),rb:lp(a.rb,b.rb,t)});
const blankG=()=>({ropes:{},labs:[],seeds:[],nodes:{},ends:{},bends:[],fx:[]});
function put(G,st,pts){const t=trace(st,pts);t.p.forEach(p=>p.l=st.l);G.ropes[st.id]=resampleR(t.p);notes(G,st.x,t.va,t.vb,st.l)}
function endsOf(G,A,B,T){G.ends={};const f=L=>{const o={};L.strands.forEach(s=>{if(s.bot.t==='b')o['b'+s.bot.k]={x:s.x,y:BOT+20,l:s.lab};if(s.top.t==='t')o['t'+s.top.k]={x:s.x,y:TOP-18,l:s.on.length?s.on[s.on.length-1].lab:s.lab}});return o},a=f(A),b=f(B);for(const k in a)G.ends[k]={...a[k],x:lp(a[k].x,(b[k]||a[k]).x,T)}}

function prepMove(m){if(m.mo)return m.mo;const A=place(S),B=place(m.S2),mo=m.mo={A,B};
  if(!m.band){mo.kind='slide';mo.a=skeleton(A);mo.b=skeleton(B);mo.lead=lead(mo);return mo}
  const b=m.band,side=(L,k)=>{const lo=b.lo,hi=b.lo+k,inn=q=>q.li>=lo&&q.li<hi,nc=L.slw[hi].length-(L.slw[lo].length-b.nd);
    return{L,lo,hi,inn,beads:L.nodes.filter(inn),bends:L.bends.filter(inn),low:L.slw[lo].slice(b.o,b.o+b.nd),high:L.slw[hi].slice(b.o,b.o+nc)}};
  const P=mo.P=side(A,b.kL),Q=mo.Q=side(B,b.kR);
  // Which way each string runs through the band: a thread if the ends match on both sides and nothing in the band branches.
  const runs=X=>{const id=new Map();X.low.forEach((s,j)=>id.set(s,[...(id.get(s)||[]),'B'+j]));X.high.forEach((s,j)=>id.set(s,[...(id.get(s)||[]),'T'+j]));const all=[],seen=new Set();
    for(const s0 of new Set([...X.low,...X.high])){if(seen.has(s0))continue;const q=[s0],e=[];let turns=0;while(q.length){const s=q.pop();if(seen.has(s))continue;seen.add(s);e.push(...(id.get(s)||[]));for(const v of X.bends)if(v.l===s||v.r===s){turns++;q.push(v.l,v.r)}}all.push(e.sort().join('-')+':'+turns/2)}return all.sort().join(' ')};
  const plain=X=>X.beads.every(q=>q.thru);
  if(plain(P)&&plain(Q)&&P.beads.length&&Q.beads.length&&P.bends.length===Q.bends.length&&P.bends.every((e,i)=>e.k===Q.bends[i].k)&&runs(P)===runs(Q)){mo.kind='thread';
    for(const X of[P,Q])X.bends.forEach((e,i)=>e.nm='c'+i);mo.a=skeleton(A,P.inn);mo.b=skeleton(B,Q.inn);
    if(Object.keys(mo.a.sts).sort().join()===Object.keys(mo.b.sts).sort().join())return threadPrep(m,mo);
    for(const X of[P,Q])X.bends.forEach(e=>delete e.nm)}
  mo.kind='knot';
  // Strings that go straight through on both sides take no part.
  const free=X=>X.low.map((s,j)=>{const i=X.high.indexOf(s);return i<0||s.on.some(o=>X.inn(o.nd))?null:j+'-'+i}),fp=free(P),fq=free(Q);
  for(const X of[P,Q]){const f=X===P?fp:fq,via=new Map(),y=(X.L.lev(X.lo)+X.L.lev(X.hi))/2;X.vias=[];X.low.forEach((s,j)=>{if(f[j]&&!(fp[j]===fq[j])){via.set(s,{y,id:'v'+j});X.vias.push('v'+j)}});X.via=via}
  // One side may be a plain string. Then the point it is drawn into lies on that string.
  const bare=X=>!X.beads.length&&!X.bends.length;mo.one=bare(Q)?'a':bare(P)?'b':null;const X=mo.one==='b'?Q:P,Z=mo.one==='b'?P:Q;
  const mean=X=>{const p=[...X.beads,...X.bends];return p.length?{x:p.reduce((a,q)=>a+q.x,0)/p.length,y:p.reduce((a,q)=>a+q.y,0)/p.length}:null};
  if(mo.one&&Z.vias.length===1){const s=[...Z.via.keys()][0],ys=[...s.on.map(o=>o.nd.y)],lo=Math.min(BOT-8,s.bot.t==='n'||s.bot.t==='e'?(s.bot.nd||s.bot.e).y-(s.bot.e?s.bot.e.h:Z.L.cc):BOT),hi=s.top.t==='n'||s.top.t==='e'?(s.top.nd||s.top.e).y+(s.top.e?s.top.e.h:Z.L.cc):TOP;
    const below=Math.min(lo,...s.on.filter(o=>o.nd.li<Z.lo).map(o=>o.nd.y-4)),above=Math.max(hi,...s.on.filter(o=>o.nd.li>=Z.lo).map(o=>o.nd.y+4)),v=Z.via.get(s);v.y=Math.max(above,Math.min(below,mean(X).y))}
  else if(mo.one&&Z.vias.length>1)mo.one=null;
  for(const X of[P,Q]){X.K=skeleton(X.L,null,X.via);const inP=new Set([...X.beads,...X.bends].map(q=>q.u).concat(X.vias));X.inP=inP;const {sts,of}=X.K,re=(st,id)=>{delete sts[st.id];st.id=id;sts[id]=st};
    X.low.forEach((s,j)=>{const st=of.get(s).find(t=>inP.has(t.b));if(st)re(st,'B'+j)});X.high.forEach((s,j)=>{const st=of.get(s).slice().reverse().find(t=>inP.has(t.a));if(st)re(st,'T'+j)})}
  const both=P.beads.filter(q=>Q.beads.some(r=>r.u===q.u)),arity=q=>GN(q.g).ins.length+GN(q.g).outs.length;mo.hub=both.sort((u,v)=>arity(v)-arity(u)||u.y-v.y)[0]||null;
  const via=X=>({x:X.vias.reduce((a,v)=>a+X.K.pts[v].x,0)/X.vias.length,y:X.vias.reduce((a,v)=>a+X.K.pts[v].y,0)/X.vias.length}),mid=X=>mo.hub?X.K.pts[mo.hub.u]:mean(X)||(X.vias.length?via(X):null);
  mo.cA=mid(P)||mid(Q);mo.cB=mid(Q)||mo.cA;return mo}

function scene(m,t){const mo=prepMove(m),T=sm(t),G=blankG();endsOf(G,mo.A,mo.B,T);(mo.kind==='slide'?slide:mo.kind==='thread'?thread:knot)(m,mo,G,t,T);return G}
// When a string would run into another on the way, move the heights first and the sides second, or the other way round.
const LEADS=[[0,1,0,1],[.35,1,0,.65],[0,.65,.35,1],[.5,1,0,.5],[0,.5,.5,1]],part=(t,a,b)=>a===0&&b===1?t:sm((t-a)/(b-a));
function between(mo,t,w){const{a,b}=mo,tx=part(t,w[0],w[1]),ty=part(t,w[2],w[3]),pts={},sts={};for(const k in a.pts)pts[k]={x:lp(a.pts[k].x,b.pts[k].x,tx),y:lp(a.pts[k].y,b.pts[k].y,ty)};for(const id in a.sts)sts[id]=mixS(a.sts[id],b.sts[id]||a.sts[id],tx);return{pts,sts,tx}}
function hits(K){const R=Object.values(K.sts).map(s=>({s,p:trace(s,K.pts).p.filter((_,i,p)=>i%2===0||i===p.length-1)}));let n=0;const o=(p,q,r)=>(q.x-p.x)*(r.y-p.y)-(q.y-p.y)*(r.x-p.x);
  R.forEach(r=>{r.x0=Math.min(...r.p.map(q=>q.x))-6;r.x1=Math.max(...r.p.map(q=>q.x))+6;r.y0=Math.min(...r.p.map(q=>q.y));r.y1=Math.max(...r.p.map(q=>q.y))});
  for(let i=0;i<R.length;i++)for(let j=0;j<i;j++){const u=R[i],v=R[j];if(u.x0>v.x1||v.x0>u.x1||u.y0>v.y1||v.y0>u.y1||[u.s.a,u.s.b].some(e=>e!=null&&(e===v.s.a||e===v.s.b)))continue;
    for(let a=0;a<u.p.length-1;a++)for(let b=0;b<v.p.length-1;b++){const p=u.p[a],q=u.p[a+1],c=v.p[b],d=v.p[b+1];if(o(p,q,c)*o(p,q,d)<0&&o(c,d,p)*o(c,d,q)<0)n++}}return n}
function lead(mo){let best=LEADS[0],bn=1e9;for(const w of LEADS){let n=0;for(let i=1;i<12;i++)n+=hits(between(mo,i/12,w));if(n<bn){bn=n;best=w}if(!n)break}return best}
function slide(m,mo,G,t){const{A,B,a,b}=mo,{pts,sts,tx}=between(mo,t,mo.lead);endsOf(G,A,B,tx);
  if(m.rule==='Eckmann–Hilton'){const k=Math.sin(Math.PI*t)*34;m.cons.forEach((u,j)=>{if(pts[u])pts[u].x+=j?-k:k})}
  for(const id in sts)put(G,sts[id],pts);
  A.nodes.forEach(q=>G.nodes[q.u]={...pts[q.u],g:q.g});A.bends.forEach(e=>G.bends.push(bendAt(e,pts[e.u])))}
function swapScene(m,t){const mo=prepMove(m),G=blankG();slide(m,mo,G,t);return G}

function knot(m,mo,G,t,T){const{P,Q,cA,cB,one,hub}=mo,first=one?one==='a':t<.5,X=first?P:Q,O=first?Q:P,k=first?T:1-T;
  // c is how far things have been drawn in. With two sides, they arrive and leave at speed, so there is no pause in the middle.
  const u=one?(first?t:1-t):first?2*t:2-2*t,c=one?sm(u):u*u*(1.6-.6*u),cy=one?sm(Math.min(1,u*1.25)):c,C=lP(cA,cB,T),W=X.K,V=O.K,pts={};
  const goal=one&&O.vias.length?{x:V.pts[O.vias[0]].x,y:V.pts[O.vias[0]].y}:C;
  for(const p in W.pts){const q=W.pts[p];if(X.inP.has(isNaN(p)?p:+p))pts[p]={x:lp(q.x,goal.x,c),y:lp(q.y,goal.y,cy)};else pts[p]=lP(q,V.pts[p]||q,k)}
  const cc=Math.max(16,Math.min(24,X.L.cc)),is=p=>p!=null&&X.inP.has(p),loose=p=>typeof p==='string',e=Math.min(1,3*(1-c));
  for(const id in W.sts){const s=W.sts[id],o=V.sts[id];let q;
    if(is(s.a)&&is(s.b))q={...s,x:lp(s.x,goal.x,c)};
    else{q=o?{...s,x:lp(s.x,o.x,k)}:{...s};if(o){if(!is(s.a)){q.ca=lp(s.ca,o.ca,k);q.ra=lp(s.ra,o.ra,k)}if(!is(s.b)){q.cb=lp(s.cb,o.cb,k);q.rb=lp(s.rb,o.rb,k)}}
      if(is(s.a)){q.ca=lp(Math.max(s.ca,8),cc,c);q.ra=lp(s.ra,1,c)}if(is(s.b)){q.cb=lp(Math.max(s.cb,8),cc,c);q.rb=lp(s.rb,1,c)}
      // A string that only brushes past the knot bends towards it smoothly.
      if(loose(s.a)){q.ea=e;q.ca=lp(cc,70,e)}if(loose(s.b)){q.eb=e;q.cb=lp(cc,70,e)}}
    put(G,q,pts)}
  const away=1-sm((c-.5)/.5);
  X.L.nodes.forEach(q=>{const mine=X.inn(q),keep=hub&&(q.u===hub.u||(q.g===hub.g&&O.beads.some(r=>r.u===q.u)));G.nodes[q.u]={...pts[q.u],g:q.g,sc:mine&&!keep?away:1,z:hub&&q.u===hub.u?2:1}});
  X.L.bends.forEach(e=>G.bends.push(bendAt(e,pts[e.u],X.inn(e)?Math.max(0,1-2.2*c):1)));
  if(!one&&!hub)G.fx.push({dot:1,...C,r:5.5*sm((c-.45)/.55)})}

// Strings with beads that slide along them. Places on a string are fractions of its length.
function string(K,id,pts){const at={};for(const i in K.sts)for(const p of[K.sts[i].a,K.sts[i].b])if(typeof p==='string')(at[p]=at[p]||[]).push(i);
  let c=id,up=null;const back=new Set();for(;;){back.add(c);const s=K.sts[c],e=up===null?(typeof s.a==='string'?'a':null):up?'b':'a',p=e&&s[e];if(typeof p!=='string')break;const n=at[p].find(i=>i!==c);if(back.has(n))break;up=K.sts[n].a===p;c=n}
  const o=[],s0=K.sts[c];up=typeof s0.a!=='string';const seen=new Set();for(;;){seen.add(c);o.push([c,up]);const s=K.sts[c],p=up?s.b:s.a;if(typeof p!=='string')break;const n=at[p].find(i=>i!==c);if(!n||seen.has(n))break;up=K.sts[n].a===p;c=n}
  return o}
function lineOf(o,sts,pts){const p=[],cut=[];let len=0;o.forEach(([id,up],n)=>{const t=trace(sts[id],pts),q=up?t.p:t.p.slice().reverse(),from=len;q.forEach(z=>{const l=p[p.length-1];if(l)len+=Math.hypot(z.x-l.x,z.y-l.y);p.push({x:z.x,y:z.y,s:len})});cut.push({id,up,from,to:len,va:t.va,vb:t.vb,x:sts[id].x})});return{p,len:len||1,cut}}
const whereOn=(R,q)=>{let b=0,d=1e9;for(let i=0;i<R.p.length-1;i++){const a=R.p[i],c=R.p[i+1],dx=c.x-a.x,dy=c.y-a.y,l=dx*dx+dy*dy,u=l?Math.max(0,Math.min(1,((q.x-a.x)*dx+(q.y-a.y)*dy)/l)):0,e=(a.x+dx*u-q.x)**2+(a.y+dy*u-q.y)**2;if(e<d){d=e;b=(a.s+(c.s-a.s)*u)/R.len}}return b};
const pointOn=(R,f)=>{const s=Math.max(0,Math.min(1,f))*R.len;let i=0;while(i<R.p.length-2&&R.p[i+1].s<s)i++;const a=R.p[i],b=R.p[i+1],u=b.s>a.s?(s-a.s)/(b.s-a.s):0;return{x:lp(a.x,b.x,u),y:lp(a.y,b.y,u)}};
function threadPrep(m,mo){const{P,Q,a,b}=mo,done=new Set();mo.lines=[];
  for(const X of[P,Q])for(const q of X.beads){const K=X===P?a:b,ids=K.of.get(q.thru).map(s=>s.id),id=ids.length===1?ids[0]:ids.find(i=>{const t=trace(K.sts[i],K.pts);return q.y<=t.p[0].y+.01&&q.y>=t.p[t.p.length-1].y-.01});if([...done].some(o=>o.some(z=>z[0]===id)))continue;const o=string(a,id);done.add(o);mo.lines.push({o})}
  for(const l of mo.lines){const has=(K,q)=>K.of.get(q.thru).some(s=>l.o.some(z=>z[0]===s.id)),RA=lineOf(l.o,a.sts,a.pts),RB=lineOf(l.o,b.sts,b.pts);
    l.A=P.beads.filter(q=>has(a,q)).map(q=>({q,f:whereOn(RA,q)}));l.B=Q.beads.filter(q=>has(b,q)).map(q=>({q,f:whereOn(RB,q)}));
    // The label at any place, with all beads where they belong.
    const lab=(K,R,X)=>f=>{const z=R.cut.find(z=>f*R.len<=z.to+.01)||R.cut[R.cut.length-1],p=pointOn(R,f),s=[...K.of].find(([,v])=>v.some(t=>t.id===z.id))[0];let w=s.lab;for(const o of s.on)if(o.nd.y>p.y)w=o.lab;return w};l.la=lab(a,RA);l.lb=lab(b,RB);
    const near=(u,v)=>{const x=GN(u).n,y=GN(v).n;let best=0;for(let i=0;i<x.length;i++)for(let j=0;j<y.length;j++){let k=0;while(i+k<x.length&&x[i+k]===y[j+k])k++;best=Math.max(best,k)}return best};
    const c=[];l.A.forEach(p=>l.B.forEach(q=>c.push([p.q.u===q.q.u?99:near(p.q.g,q.q.g),p,q])));c.sort((x,y)=>y[0]-x[0]);l.pairs=[];for(const[,p,q]of c)if(!p.to&&!q.to){p.to=q;q.to=p;l.pairs.push([p,q])}}
  mo.snap=m.r&&m.r.anim&&m.r.anim.snap;return mo}
function thread(m,mo,G,t,T){const{A,B,a,b,P,Q}=mo,pts={},sts={};for(const k in a.pts)pts[k]=lP(a.pts[k],b.pts[k]||a.pts[k],T);for(const id in a.sts)sts[id]=mixS(a.sts[id],b.sts[id],T);
  const used=new Set(mo.lines.flatMap(l=>l.o.map(z=>z[0])));for(const id in sts)if(!used.has(id))put(G,sts[id],pts);
  A.nodes.forEach(q=>{if(!P.inn(q))G.nodes[q.u]={...pts[q.u],g:q.g}});
  A.bends.forEach(e=>{const p=pts[e.nm??e.u];if(!P.inn(e))return G.bends.push(bendAt(e,p));const f=Q.bends[P.bends.indexOf(e)];if(GN(f.g).n===GN(e.g).n)G.bends.push(bendAt(e,p));else G.bends.push(bendAt(e,p,1-sm(2*t)),bendAt(f,p,sm(2*t-1)))});
  mo.lines.forEach((l,n)=>{const R=lineOf(l.o,sts,pts),walls=[];let lab;
    if(mo.snap)lab=snap(m,mo,l,R,G,t,walls);
    else{const now=l.pairs.map(([p,q])=>({p,q,f:lp(p.f,q.f,T)}));now.forEach(({p,q,f})=>{walls.push(f);G.nodes['p'+p.q.u]={...pointOn(R,f),g:p.q.g,g2:q.q.g,mix:sm((t-.38)/.24),z:2}});
      // Beads without a partner run into the nearest bead that has one, or out of it.
      const lone=(L,w,pre)=>L.filter(p=>!p.to).map(p=>{const near=now.slice().sort((x,y)=>Math.abs(x.f-p.f)-Math.abs(y.f-p.f))[0],f=lp(p.f,near?near.f:.5,w);if(w<1){walls.push(f);G.nodes[pre+p.q.u]={...pointOn(R,f),g:p.q.g,sc:1-sm((w-.55)/.45),z:1}}return{p,f}});
      const la=lone(l.A,sm(2*t),'a'),lb=lone(l.B,sm(2-2*t),'b');
      // Behind a bead the string already has its new colour.
      lab=f=>{for(const z of now)if((f-z.p.f)*(f-z.f)<0)return l.lb(f);if(la.length||lb.length){if(t<.5){for(const z of la)if((f-z.p.f)*(f-z.f)<0)return l.la(z.p.f+(z.f>z.p.f?-.004:.004));return l.la(f)}for(const z of lb)if((f-z.p.f)*(f-z.f)<0)return l.lb(z.p.f+(z.f>z.p.f?-.004:.004));return l.lb(f)}return l.la(f)}}
    const out=[];R.cut.forEach((z,i)=>{const s0=z.from/R.len,s1=z.to/R.len,ws=[s0,...walls.filter(w=>w>s0&&w<s1).sort((x,y)=>x-y),s1];
      for(let j=0;j<ws.length-1;j++){const u=ws[j],v=ws[j+1],l1=lab((u+v)/2),yy=[pointOn(R,u).y,pointOn(R,v).y],lo=Math.min(z.va,Math.max(...yy)),hi=Math.max(z.vb,Math.min(...yy));
        out.push({...pointOn(R,u),l:l1});R.p.forEach(p=>{const f=p.s/R.len;if(f>u&&f<v)out.push({x:p.x,y:p.y,l:l1})});out.push({...pointOn(R,v),l:l1});notes(G,z.x,lo,hi,l1)}});
    G.ropes['line'+n]=resampleR(out)})}
// π ∘ ⟨f, g⟩ = f: the pair splits, the half that π throws away leaves with π, and the other half stays on the string.
function snap(m,mo,l,R,G,t,walls){const s=mo.snap,back=/\(reversed\)$/.test(m.rule);if(back)t=1-t;const A=back?l.B:l.A,B=back?l.A:l.B,la=back?l.lb:l.la,lb=back?l.la:l.lb;
  const pr=A.find(z=>z.q.g===s.pair),pj=A.find(z=>z.q.g===s.proj),ph=(a,b)=>sm((t-a)/(b-a)),u1=ph(0,.3),u2=ph(.2,.6),u3=ph(.55,1),u4=ph(.7,1),fK=B.reduce((a,z)=>a+z.f,0)/B.length,fp=lp(pr.f,fK,u3),base=pointOn(R,fp),many=B.length>1;
  const touch=2*BR/R.len*Math.sign(pj.f-pr.f),fj=lp(pj.f,pr.f+touch,u2),on=pointOn(R,fj),dx=44*u1+190*u3*u3,dy=-46*u3,go=1-ph(.72,1);
  if(u1<1)G.nodes['a'+pr.q.u]={...base,g:s.pair,al:1-ph(.08,.3),z:3};
  if(u1>0){G.fx.push({bead:1,x:pointOn(R,pr.f).x+dx,y:pointOn(R,pr.f).y+dy,n:s.drop,al:u1*go});if(!many||u4<1)G.fx.push({bead:1,...base,n:s.keep,al:u1*(many?1-u4:1)})}
  G.nodes['a'+pj.q.u]={x:on.x+190*u3*u3+20*u3,y:on.y+dy,g:s.proj,al:go,z:4};
  if(many&&u4>0)B.forEach(z=>G.nodes['b'+z.q.u]={...pointOn(R,lp(fp,z.f,u4)),g:z.q.g,al:u4,z:1});
  walls.push(fp);if(u3<.05)walls.push(fj);const e=.004*Math.sign(pj.f-pr.f);
  return f=>{const past=(f-fp)*e>0;if(u4>0&&many)return lb(past?.999*(e>0?1:0)+.0005:(e>0?.0005:.9995));if(!past)return la(pr.f-e);return u3<.05&&(f-fj)*e<0?la(pr.f+e):la(pj.f+e)}}

// ---------- regions ----------
const cols=Math.round((X1-X0)/RC),rows=Math.round((BOT-TOP)/RC);
const hex=h=>[parseInt(h.slice(1,3),16),parseInt(h.slice(3,5),16),parseInt(h.slice(5,7),16)];
function regions(G,m,t){
  const Nn=cols*rows,wall=new Uint8Array(Nn),comp=new Int32Array(Nn).fill(-1);
  const cell=(x,y)=>{const cx=Math.floor((x-X0)/RC),cy=Math.floor((y-TOP)/RC);return cx<0||cy<0||cx>=cols||cy>=rows?-1:cy*cols+cx};
  for(const k in G.ropes){if(G.ral&&G.ral[k]!=null&&G.ral[k]<0.5)continue;const p=G.ropes[k];for(let i=0;i<p.length-1;i++){const a=p[i],b=p[i+1],m=Math.ceil(Math.hypot(b.x-a.x,b.y-a.y)/1.5)+1;for(let j=0;j<=m;j++){const c=cell(a.x+(b.x-a.x)*j/m,a.y+(b.y-a.y)*j/m);if(c>=0)wall[c]=1}}}
  let nc=0;const mem=[];
  for(let i=0;i<Nn;i++){if(wall[i]||comp[i]>=0)continue;const q=[i],mm=[];comp[i]=nc;while(q.length){const c=q.pop();mm.push(c);const x=c%cols,y=(c/cols)|0;for(const[dx,dy]of[[1,0],[-1,0],[0,1],[0,-1]]){const X=x+dx,Y=y+dy;if(X<0||Y<0||X>=cols||Y>=rows)continue;const j=Y*cols+X;if(!wall[j]&&comp[j]<0){comp[j]=nc;q.push(j)}}}mem.push(mm);nc++}
  const votes=Array.from({length:nc},()=>({}));
  for(const s of G.seeds){let c=cell(s.x,s.y);if(c<0)continue;if(comp[c]<0){for(const d of[1,-1,2,-2,3,-3]){const c2=cell(s.x+d*RC,s.y);if(c2>=0&&comp[c2]>=0){c=c2;break}}}if(comp[c]>=0){const v=votes[comp[c]];v[s.c]=(v[s.c]||0)+1}}
  const bc=baseCat(),cat=votes.map(v=>{let b=bc,m=0;for(const k in v)if(v[k]>m){m=v[k];b=k}return b});
  const at=(x,y)=>{const c=comp[cell(x,y)];return c>=0?cat[c]:null};if(t<0)return{at,labels:[]}; // only asked what is where
  const tint=k=>[...hex(CD[k][2]).map(v=>255-(255-v)*.42),255],tints=cat.map(tint),plain=tint(bc);
  const off=document.createElement('canvas');off.width=cols;off.height=rows;const ox=off.getContext('2d'),im=ox.createImageData(cols,rows);
  for(let i=0;i<Nn;i++){let c=comp[i];if(c<0){const x=i%cols,y=(i/cols)|0;for(const[dx,dy]of[[1,0],[-1,0],[0,1],[0,-1],[2,0],[-2,0],[0,2],[0,-2]]){const X=x+dx,Y=y+dy;if(X>=0&&Y>=0&&X<cols&&Y<rows&&comp[Y*cols+X]>=0){c=comp[Y*cols+X];break}}}im.data.set(c>=0?tints[c]:plain,i*4)}
  ox.putImageData(im,0,0);
  return{off,at,labels:m?letters(m,t):lettersAt(mem,cat,wall)};
}
// At rest, each region's letter sits as near the middle of the region as it can without touching a string.
function lettersAt(mem,cat,wall){const far=new Float32Array(cols*rows),at=(x,y)=>x<0||x>=cols?0:y<0||y>=rows?1e3:far[y*cols+x],out=[];
  for(let y=0;y<rows;y++)for(let x=0;x<cols;x++)far[y*cols+x]=wall[y*cols+x]?0:Math.min(at(x-1,y)+1,at(x,y-1)+1,at(x-1,y-1)+1.4,at(x+1,y-1)+1.4);
  for(let y=rows-1;y>=0;y--)for(let x=cols-1;x>=0;x--)far[y*cols+x]=Math.min(far[y*cols+x],at(x+1,y)+1,at(x,y+1)+1,at(x+1,y+1)+1.4,at(x-1,y+1)+1.4);
  mem.forEach((m,ci)=>{const c=cat[ci];if(m.length<160||!CD[c][0])return;let sx=0,sy=0,room=0;for(const i of m){sx+=i%cols;sy+=(i/cols)|0;room=Math.max(room,far[i])}sx/=m.length;sy/=m.length;room=Math.min(5,room);
    let best=m[0],bd=1e9;for(const i of m){if(far[i]<room)continue;const d=Math.hypot(i%cols-sx,((i/cols)|0)-sy);if(d<bd){bd=d;best=i}}out.push({x:X0+(best%cols+.5)*RC,y:TOP+(((best/cols)|0)+.5)*RC,t:CD[c][0],c})});
  return out}
// During a move a letter glides straight to its new place. If that would take it through another category, or it has nowhere to go, it fades instead.
function letters(m,t){const f=m.fly||(m.fly=flights(m)),u=sm(t);return f.map(({a,b})=>a&&b?{...b,x:lp(a.x,b.x,u),y:lp(a.y,b.y,u)}:a?{...a,al:1-sm(t/.4)}:{...b,al:sm((t-.6)/.4)})}
function flights(m){const A=regions(cur).labels,B=regions(m.L2||(m.L2=layout(m.S2))).labels,out=[],pairs=[];
  A.forEach((a,i)=>B.forEach((b,j)=>{if(a.c===b.c)pairs.push([Math.hypot(a.x-b.x,a.y-b.y),i,j])}));pairs.sort((p,q)=>p[0]-q[0]);
  const mid=[.25,.5,.75].map(t=>[sm(t),regions(m.band?scene(m,t):swapScene(m,t),m,-1)]),ua=new Set(),ub=new Set();
  for(const[,i,j]of pairs){if(ua.has(i)||ub.has(j))continue;const a=A[i],b=B[j];if(mid.some(([u,r])=>{const c=r.at(lp(a.x,b.x,u),lp(a.y,b.y,u));return c&&c!==a.c}))continue;ua.add(i);ub.add(j);out.push({a,b})}
  A.forEach((a,i)=>{if(!ua.has(i))out.push({a})});B.forEach((b,j)=>{if(!ub.has(j))out.push({b})});return out}

// ---------- drawing ----------
function path(ctx,p,a,b){ctx.beginPath();ctx.moveTo(p[a].x,p[a].y);for(let i=a+1;i<b;i++){ctx.quadraticCurveTo(p[i].x,p[i].y,(p[i].x+p[i+1].x)/2,(p[i].y+p[i+1].y)/2)}ctx.lineTo(p[b].x,p[b].y)}
const SERIF='"STIX Two Text","Times New Roman",Times,serif',INK='#111',ACC='#a11d10',BF='italic 18px '+SERIF;
function beadW(ctx,name){ctx.font=BF;return Math.max(2*BR,ctx.measureText(name).width+24)}
// A bead. With a second name, one name fades into the other.
function bead(ctx,x,y,name,glow,al,sc,name2,mix){al=al??1;sc=sc??1;if(sc<=0.02||al<=0.01)return;mix=name2?mix:0;ctx.save();ctx.globalAlpha=al;ctx.translate(x,y);ctx.scale(sc,sc);const w=mix?beadW(ctx,name)*(1-mix)+beadW(ctx,name2)*mix:beadW(ctx,name),h=2*BR;
  if(glow){ctx.beginPath();ctx.roundRect(-w/2-7,-h/2-7,w+14,h+14,BR+7);ctx.fillStyle='rgba(161,29,16,.16)';ctx.fill()}
  ctx.beginPath();ctx.roundRect(-w/2,-h/2,w,h,BR);ctx.fillStyle='#fff';ctx.fill();ctx.lineWidth=1.6;ctx.strokeStyle=INK;ctx.stroke();
  ctx.fillStyle=INK;ctx.font=BF;ctx.textAlign='center';ctx.textBaseline='middle';const word=(n,a)=>{if(a>0){ctx.globalAlpha=al*a;ctx.fillText(n,0,1)}};if(name2){word(name,1-1.6*mix);word(name2,1.6*mix-.6)}else word(name,1);ctx.restore()}
let FS=1; // larger lettering on small boards
function label(ctx,t,x,y,col,sz,al){ctx.globalAlpha=al??1;ctx.font=`italic ${(sz||16)*FS}px ${SERIF}`;ctx.textAlign='center';ctx.textBaseline='middle';ctx.lineWidth=4;ctx.strokeStyle='rgba(255,255,255,.9)';ctx.strokeText(t,x,y);ctx.fillStyle=col;ctx.fillText(t,x,y);ctx.globalAlpha=1}
const wcol=l=>lv.WI[l]?.col||'#888';
function drawG(ctx,G,reg,o){
  o=o||{};
  // The homepage spreads the picture out: it runs from x0 to x1, and its outer colours carry on to l and r.
  const x0=o.x0??X0,x1=o.x1??X1,l=o.l??x0,r=o.r??x1;ctx.fillStyle='#fff';ctx.fillRect(Math.min(0,l),0,Math.max(W,r)-Math.min(0,l),W);
  ctx.save();ctx.imageSmoothingEnabled=true;if(l<x0)ctx.drawImage(reg.off,0,0,1,rows,l,TOP,x0-l+1,BOT-TOP);if(r>x1)ctx.drawImage(reg.off,cols-1,0,1,rows,x1-1,TOP,r-x1+1,BOT-TOP);ctx.drawImage(reg.off,x0,TOP,x1-x0,BOT-TOP);ctx.restore();
  ctx.font='italic 30px '+SERIF;ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle='rgba(30,25,40,.22)';reg.labels.forEach(l=>{ctx.globalAlpha=l.al??1;ctx.fillText(l.t,l.x,l.y)});ctx.globalAlpha=1;
  ctx.strokeStyle='#bbb';ctx.lineWidth=1;ctx.beginPath();ctx.moveTo(l,TOP);ctx.lineTo(r,TOP);ctx.moveTo(l,BOT);ctx.lineTo(r,BOT);ctx.stroke();
  ctx.lineCap='round';ctx.lineJoin='round';
  for(const k in G.ropes){const p=G.ropes[k];ctx.globalAlpha=G.ral?.[k]??1;
    if(o.hi&&o.hi.has(k)){ctx.strokeStyle='rgba(161,29,16,.16)';ctx.lineWidth=16;path(ctx,p,0,N-1);ctx.stroke()}
        let a=0;for(let i=1;i<=N;i++){if(i===N||p[i].l!==p[a].l){ctx.strokeStyle=wcol(p[a].l);ctx.lineWidth=o.small?5:3;path(ctx,p,a,Math.min(i,N-1));ctx.stroke();a=i}}
    ctx.globalAlpha=1}
  for(const k in G.ends){const e=G.ends[k];label(ctx,wn(e.l),e.x,e.y,wcol(e.l),18)}
  if(!o.small){G.bends.forEach(b=>label(ctx,b.t,b.x,b.y,INK,18,b.al));
    for(const q of G.labs)label(ctx,wn(q.l),q.x,q.y,wcol(q.l),16,q.al)}
  const ks=Object.keys(G.nodes).sort((a,b)=>(G.nodes[a].z??1)-(G.nodes[b].z??1));
  for(const u of ks){const b=G.nodes[u],g=GN(b.g);bead(ctx,b.x,b.y,g.n,o.hb==u,b.al,b.sc,b.g2&&b.g2!==b.g?GN(b.g2).n:null,b.mix)}
  for(const f of G.fx||[]){if(f.bead)bead(ctx,f.x,f.y,f.n,false,f.al);else if(f.dot&&f.r>.2){ctx.fillStyle=INK;ctx.beginPath();ctx.arc(f.x,f.y,f.r,0,7);ctx.fill()}}
}

// Give every bead its own number, so that it can be followed from one diagram to the next.
function withU(St){return{bottom:St.bottom,layers:St.layers.map(l=>({...l,u:++UID}))}}
