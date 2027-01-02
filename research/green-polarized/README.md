# Polarização dos menores Green e compensação na fonte completada

Continuação do [#361](../green-orientation/README.md). Usamos os dois perfis
iniciais, antes das diferenças divididas. A ordem N é a do menor de Hurwitz.

## Uma fonte, um ponto por linha

Sejam K(x,k) integráveis para uma medida σ-finita ν, A[k] = ∫ K(x,k) dν,
L(x,k) = (k+1) K(x,k+1) e B[k] = (k+1) A[k+1]. Suponha A[0] B[0] ≠ 0.
Escreva a=A/A[0], b=B/B[0]. Para i,j começando em zero, faça k=j−⌊i/2⌋.
A linha i de R lê zero se k<0, L(xᵢ,k) para i par ou K(xᵢ,k) para i ímpar.

$$
\int \det R(\mathbf x)\,d\nu^{\otimes N}(\mathbf x)
=\det H(A,B)
=B[0]^{\lceil N/2\rceil} A[0]^{\lfloor N/2\rfloor}\Delta_N(a,b).
$$

[Polar.lean](Polar.lean) prova a identidade para todo N. Na expansão por
permutações, cada produto contém uma avaliação por linha. A integrabilidade
desses produtos permite Fubini. Todos os índices leem a mesma família K.
Usar um único x para todas as linhas em geral daria outro integral.
A normalização é feita com os dois valores completos. Se a medida for dividida
em partes, o produto inclui todas as palavras de comprimento N nessas partes.
É possível simetrizar R **depois de tomar o determinante** por média sobre
permutações dos pontos, conservando o integral.

## Duas leituras do bordo theta

Na [convenção anterior](../material-integral-certificate/REPORT.md), escreva
Θ(u)=2 Σ_{m≥1} exp(u/2−πm² exp(2u)), Tₚ=∫₀^∞ uᵖ Θ(u) du e A[k]=(−1)^k c_k.
Use a união disjunta de um átomo de massa um e do semieixo com medida Θ(u) du.
O átomo lê (1/2,0,0,…). No interior K(u,0)=−1/4 e

$$
K(u,j+1)=\frac{u^{2j}}{(2j)!}-\frac{u^{2j+2}}{4(2j+2)!}.
$$

Assim A[0]=1/2−T₀/4. Na ordem dois a média simétrica interior é
1+x²y²/64−(x⁴+y⁴)/384. É positiva em (1,1) e negativa em (1,6).
A média átomo/interior é −(y²−y⁴/48)/4 e o par de átomos dá zero.
Com t=T₀, u=T₂, v=T₄ a soma dá

$$
\det H(A,B)_2=t^2+u^2/64-tv/192-(u-v/48)/2.
$$

Podemos também absorver o bordo de forma exata. Pela transformação theta
de Jacobi, Θ(u)−Θ(−u)=exp(−u/2)−exp(u/2), logo Θ′(0)=−1/2.
Ponha Φ=Θ″−Θ/4. Cada parcela de Θ recebe o fator 4s²−6s,
s=πm² exp(2u)≥π, portanto Φ>0. O decaimento exponencial em s domina
as derivadas e todos os pesos polinomiais no semieixo. Duas integrações
por partes dão A[k]=M₂ₖ/(2k)! com Mₚ=∫₀^∞ uᵖ Φ(u) du. Para k=0,
−Θ′(0) recupera exatamente 1/2. Para k≥1 ambos os bordos em zero somem.
Logo a mesma identidade polarizada admite K(u,k)=u^(2k)/(2k)! e dν=Φ du.

$$
S_2(x,y)=\frac{6x^2y^2-x^4-y^4}{24},\qquad
12\det H(A,B)_2=3M_2^2-M_0M_4.
$$

É o negativo do quarto cumulante da lei simetrizada de densidade
Φ(|x|)/(2M₀), multiplicado por M₀². A mudança de sinal local persiste.

### Uma condição suficiente de compensação angular

Em x=r cos θ, y=r sin θ, S₂=−r⁴ cos(4θ)/24. Por simetria basta
0≤θ≤π/4. Emparelhe θ em (0,π/8) com π/4−θ. O kernel troca de sinal
com a mesma magnitude, e o segundo par de quadrados é mais equilibrado
com a mesma soma. Se t ↦ log Φ(√t) for estritamente côncava, o produto
das densidades aumenta no segundo par, dando integral estritamente positivo.
Essa concavidade é uma condição suficiente a investigar. A positividade de
Φ isoladamente não decide a comparação. Para N maior, uma referência útil
é a gaussiana exp(−c u²), c>0. Por integração por partes B=A/(4c),
portanto todos os menores N≥2 se anulam. Como cada termo não nulo do
determinante suave tem o mesmo grau total (a soma dos índices de coluna
é fixa), o fator radial gaussiano se separa e a média angular uniforme
no ortante se anula em toda ordem N≥2.

## Teste C3 com três etiquetas formais

[probe.py](probe.py) usa a realização aritmética de [rebuild.py](../c3-age/rebuild.py).
Para cada corte M, separe a cabeça em interior I (inclui a semente) e
correção explícita de bordo E. T é a diferença das cabeças 1200 e M mais
o resto em 1200. Aplique o mesmo fator de completamento a cada parte.
O bordo E é próprio da C3. Não há identificação termo a termo com o átomo theta.

O programa forma o determinante sobre o polinômio homogêneo em I,E,T.
Cada estado guarda colunas ocupadas e os graus em E e T. A inclusão da coluna j
troca o sinal uma vez por coluna já ocupada maior que j. Só se agrupam palavras
com o mesmo monômio e o mesmo conjunto de colunas, pois as extensões futuras
usam exatamente esses dados. A leitura final em (1,1,1) precede a divisão
pelas massas completas. Os puros são os três monômios de uma única etiqueta.
As razões abaixo usam o determinante bruto completo como denominador.

| M | N | puros / total | soma dos módulos dos coeficientes / total |
|---|---|---|---|
|128|12|−3,250 × 10⁹³|1,901 × 10⁹⁵|
|512|12|−7,399 × 10⁹⁴|4,729 × 10⁹⁶|
|1200|12|−1,218 × 10⁹⁵|7,782 × 10⁹⁶|

Nos três cortes Δ₁₂ ≈ 8,13292625205 × 10⁻¹⁰⁹. Em 19 das 36 leituras
os puros somados são negativos. Os 36 totais são positivos e compatíveis
entre cortes e com #361 (N=1 por definição). São 12 ordens repetidas.
[terms.csv](terms.csv) guarda 1362 bolas decimais com 160 dígitos solicitados.
O programa relê essas bolas e verifica o sinal bruto. [summary.csv](summary.csv)
é apenas diagnóstico, com arredondamento insuficiente para refazer a soma.

## Reprodução e alcance

Execute `bash check.sh /caminho/para/CSA` com Mathlib do projeto e
python-flint 0.8.0. Arb usa 1800 bits e resto de ordem 500 no corte profundo.
Os testes dependem das estimativas analíticas do laboratório C3.
Lean verifica Fubini por linhas, normalização, polarização e identidades
algébricas de ordem dois. A especialização analítica theta, o argumento
angular e a correspondência com a realização C3 estão fora dessa auditoria.
A positividade geral e a correspondência com os canais Bézout nativos seguem abertas.
