// Exact batched XOR-factor containment, one bit per possible row (n <= 6).
#include <cuda_runtime.h>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

inline void check(cudaError_t s) {
    if (s != cudaSuccess) throw std::runtime_error(cudaGetErrorString(s));
}
template<int W>
__global__ void count_matches(const unsigned char* __restrict__ factors,
                              unsigned int nfactor, unsigned long long total,
                              unsigned long long target, unsigned long long* out,
                              unsigned long long* first_pair) {
    unsigned long long p = (unsigned long long)blockIdx.x * blockDim.x + threadIdx.x;
    bool hit = false;
    if (p < total) {
        unsigned int i = (unsigned int)(p / nfactor), j = (unsigned int)(p % nfactor);
        const unsigned char* a = factors + i*W;
        const unsigned char* b = factors + j*W;
        unsigned long long mask = 0;
        #pragma unroll
        for(int x=0; x<W; ++x) {
            unsigned int av = a[x];
            #pragma unroll
            for(int y=0; y<W; ++y) mask |= 1ULL << (av ^ b[y]);
        }
        hit = (mask & target) == target;
    }
    if (hit) atomicMin(first_pair,p);
    unsigned int votes = __ballot_sync(0xffffffff, hit);
    if ((threadIdx.x & 31) == 0 && votes) atomicAdd(out,(unsigned long long)__popc(votes));
}
int main(int argc,char** argv) {
    try {
        if (argc != 6) throw std::runtime_error("usage: scan N FACTOR_COUNT LEFT_COUNT TARGET_HEX FACTORS_BIN");
        int n = std::stoi(argv[1]);
        unsigned int nf = std::stoul(argv[2]), nl = std::stoul(argv[3]);
        unsigned long long target = std::stoull(argv[4],nullptr,16);
        if (n<2 || n>6 || nf==0 || nl==0 || nl>nf) throw std::runtime_error("invalid scan parameters");
        std::vector<unsigned char> host((size_t)nf*(n+1));
        std::ifstream in(argv[5],std::ios::binary);
        if (!in.read(reinterpret_cast<char*>(host.data()),host.size()) || in.peek()!=EOF)
            throw std::runtime_error("factor file size mismatch");
        for(auto x:host) if(x >= (1U<<n)) throw std::runtime_error("row mask out of range");
        unsigned char* dev=nullptr;
        unsigned long long* result=nullptr;
        unsigned long long* witness=nullptr;
        check(cudaMalloc(&dev,host.size()));
        check(cudaMalloc(&result,sizeof(*result)));
        check(cudaMalloc(&witness,sizeof(*witness)));
        check(cudaMemcpy(dev,host.data(),host.size(),cudaMemcpyHostToDevice));
        check(cudaMemset(result,0,sizeof(*result)));
        check(cudaMemset(witness,0xff,sizeof(*witness)));
        unsigned long long total=(unsigned long long)nf*nl;
        constexpr int block=256;
        unsigned int grid=(unsigned int)((total+block-1)/block);
        cudaEvent_t first,last;
        check(cudaEventCreate(&first)); check(cudaEventCreate(&last));
        check(cudaEventRecord(first));
        switch(n) {
            case 2: count_matches<3><<<grid,block>>>(dev,nf,total,target,result,witness); break;
            case 3: count_matches<4><<<grid,block>>>(dev,nf,total,target,result,witness); break;
            case 4: count_matches<5><<<grid,block>>>(dev,nf,total,target,result,witness); break;
            case 5: count_matches<6><<<grid,block>>>(dev,nf,total,target,result,witness); break;
            case 6: count_matches<7><<<grid,block>>>(dev,nf,total,target,result,witness); break;
        }
        check(cudaGetLastError());
        check(cudaEventRecord(last)); check(cudaEventSynchronize(last));
        float ms=0;check(cudaEventElapsedTime(&ms,first,last));
        unsigned long long count=0, pair=0;
        check(cudaMemcpy(&count,result,sizeof(count),cudaMemcpyDeviceToHost));
        check(cudaMemcpy(&pair,witness,sizeof(pair),cudaMemcpyDeviceToHost));
        check(cudaEventDestroy(first));check(cudaEventDestroy(last));
        check(cudaFree(witness));check(cudaFree(result));check(cudaFree(dev));
        std::cout << "{\"matches\":" << count << ",\"kernel_ms\":" << ms << ",\"first_pair\":";
        if (count) std::cout << pair; else std::cout << "null";
        std::cout << "}" << std::endl;
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << std::endl; return 1;
    }
}
