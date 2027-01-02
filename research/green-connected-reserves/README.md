# Reservas conectadas dos cumulantes

Continua o [#363](../green-theta-curvature/README.md). Defina
hⱼ=(−1)ʲ [zʲ] A′(z)/A(z), τ(n,s)=det[hᵢ₊ⱼ₊ₛ] com 0≤i,j<n e τ(0,s)=1.
A orientação de ordem 2r usa τ(r,1) e a de ordem 2r+1 usa τ(r+1,0),
pela redução triangular do #363. Aqui n é o tamanho Hankel.

## Transporte com os cruzamentos

A identidade clássica de Desnanot–Jacobi dá

$$
\tau(n+1,s)\tau(n-1,s+2)
=\tau(n,s)\tau(n,s+2)-\tau(n,s+1)^2.
$$

Para ver os sinais, use como núcleo as linhas e colunas 1,…,n−1
do bloco de tamanho n+1 e acrescente os índices 0,n ao final.
A permutação simultânea preserva o determinante. Os dois menores diagonais
são τ(n,s) e τ(n,s+2). Nos dois cruzamentos, mover o índice 0 do fim ao
início em apenas um eixo dá o mesmo fator (−1)^(n−1), que desaparece no
produto. [Connected.lean](Connected.lean) prova a condensação para núcleo
invertível arbitrário por Schur, mantendo separados os dois cruzamentos.
A identificação dos índices acima é manual. A identidade sem hipótese de
inversibilidade segue por continuidade perturbando o núcleo por εI.

Com núcleo positivo em determinante e termo central não nulo, a próxima
orientação é positiva se e somente se

$$
R(n,s)=\frac{\tau(n,s)\tau(n,s+2)}{\tau(n,s+1)^2}>1.
$$

R(1,0) e R(1,1) são exatamente as duas razões do #363. Para
g(x,y,z)=xz−y², a próxima comparação usa três diferenças g vizinhas.
A mudança sob perturbação conjunta é xδz+zδx−2yδy+g(δx,δy,δz).
A identidade conserva o termo misto δxδz. O critério exige os menores
deslocados e por si só não garante que a desigualdade se propague.

## Uma única densidade que passa até D5 e falha em D6

Seja φ a gaussiana padrão e p=49999/100000. Tome

$$
f_p(x)=(1-p)\varphi(x)+\tfrac p2[\varphi(x-1)+\varphi(x+1)].
$$

Sua geradora par na variável z é A(z)=exp(z/2)(1−p+p cosh √z).
A síntese vem antes da derivada logarítmica. O fator gaussiano soma 1/2
a h₀. O teorema Lean quotient verifica as seis equações de convolução
para o outro fator e obstruction verifica os sinais nos mesmos racionais.

A concavidade estrita de log fₚ(√t) vale para este p e para p suficientemente
perto de 1/2. De fato, a parte não afim é log(λ+cosh √t), com
λ=exp(1/2)(1−p)/p<2 (exp(1/2)<5/3 pela série, usando razão ≤1/6 a partir
do termo de grau dois). Para x=√t>0, o sinal oposto ao da segunda derivada
é o de

    sinh x cosh x − x − λ(x cosh x − sinh x).

Como x cosh x−sinh x é positivo, basta λ=2. O coeficiente de x^(2k+1)
para k≥1 é (4^k−4k)/(2k+1)!, nulo em k=1 e positivo para k≥2.

[Frações exatas](mixture.txt) e [teste](probe.py) dão h₀,…,h₅ positivos,
τ(2,s)>0 para s=0,…,3 e τ(3,0)>0, mas τ(3,1)<0.
Em particular R(2,0)≈21,17171 e R(2,1)≈0,85734. Os quatro menores
adjacentes de ordem dois são positivos e ainda assim falha a comparação
entre eles. Esta mistura é um teste de suficiência fora da C3.

## Obstrução para qualquer prefixo finito

Para qualquer coleção finita de pares (n,s) com n≥1, s≥0, existe um p<1/2
com a concavidade acima e todos esses τ positivos, mas com algum hⱼ negativo.

1. Em p=1/2 o fator da mistura é cosh²(√z/2). Para demonstrar a positividade
   estrita, aproxime cosh(√z/2) por
   Pₘ(z)=((1+√z/(2m))^m+(1−√z/(2m))^m)/2.
   Os coeficientes convergem grau a grau. As raízes são −1/tₘₖ com
   tₘₖ=[2m tan((2k+1)π/(2m))]^(−2), 0≤k<⌊m/2⌋, como se vê substituindo
   √z imaginário e tomando a parte real. São distintas e esgotam o grau.
   Para exp(z/2)Pₘ² os hⱼ valem δⱼ₀/2+2 Σₖ tₘₖ^(j+1).
   A forma de τ(n,s) sobre um polinômio q de grau <n domina a soma
   dos primeiros n termos 2 tₘₖ^(s+1) q(tₘₖ)² para m≥2n. No limite
   tₘₖ→[(2k+1)π]^(−2), n pontos distintos positivos. Para q não nulo
   ao menos uma avaliação sobrevive. O limite é definido positivo.
2. Cada menor finito é contínuo em p pois A(0)=1. A coleção toda permanece
   positiva para p suficientemente próximo de 1/2 pela esquerda.
3. Para 0<p<1/2 a série Σ hⱼ wʲ representa A′(−w)/A(−w). Seu raio R é
   finito, pois 1−p+p cos √w tem zero complexo em
   w=(π+i arcosh((1−p)/p))², gerando polo. No semieixo real positivo
   o denominador da mistura é ≥1−2p>0, então a função é analítica em R.
   Se todos os coeficientes fossem não negativos, a série de Taylor
   centrada em R−δ convergiria em R+δ para δ pequeno (há um disco de
   analiticidade em R de raio maior que 3δ). Expandindo suas derivadas
   pela série original e trocando somas não negativas, a fórmula binomial
   daria Σ hⱼ(R+δ)ʲ finita, contradição. Assim algum hⱼ é negativo.
   Ele aparece na diagonal da torre sem deslocamento ou da deslocada,
   impossibilitando a positividade de todos os menores principais iniciais.

Este argumento analítico é manual. O parâmetro depende do prefixo escolhido.

## C3 e reprodução

Execute `bash check.sh /caminho/para/CSA` com Mathlib e python-flint 0.8.0.
Usamos Arb a 2600 bits, grau 64, resto de ordem 600 no corte 1200.
Os três canais interior, bordo e cauda são sintetizados em cada coeficiente
de A antes da divisão de séries. Os determinantes são calculados diretamente
por eliminação e as duas expressões da condensação são comparadas por
sobreposição e sinal. Nenhuma estimativa de módulos substitui os cruzamentos.

[reserves.csv](reserves.csv) contém 240 pares (n,s) por corte, 1≤n≤15,
0≤s≤31−2n. As 720 leituras passaram e os intervalos correspondentes se
sobrepõem. Os cortes 128, 512, 1200 compartilham o resto profundo.
R(2,0)≈3,10195820 e R(2,1)≈1,36780331. Os dados são condicionados às
estimativas herdadas da C3. Nem o cálculo Arb nem a redução geral do #363
são provas Lean aqui. Continua aberta a desigualdade em todas as ordens
para a fonte theta específica.
